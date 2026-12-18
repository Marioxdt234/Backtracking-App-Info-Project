using UnityEngine;
using System.IO;
using System.Text;
using System.Collections;
using System.Collections.Generic;

// =====================================================================
//  InfoApp - aplicatie Unity (Android) despre algoritmi de backtracking.
//  Tot ecranul se deseneaza din OnGUI (fara Canvas / prefaburi).
//  Structura pe scurt:
//    - cur = ecranul curent: -1 meniu, 0-5 permutari/aranjamente/combinari,
//      6 cercuri, 7 saritura calului, 8 sudoku, 9 echipa, 10 aplicatii,
//      11 pagina de informatii despre probleme
//    - Update()  = logica pe cadru (timere, camera, buton inapoi)
//    - OnGUI()   = alege ce ecran se deseneaza
//    - Compute() / Rec() / Iter() = backtracking-ul propriu-zis (1-6)
//    - StepOnce() = acelasi backtracking, dar un pas pe rand (PAS CU PAS)
//    - Sud*()    = joc + rezolvare Sudoku
//    - BuildSols() / Gen() = solutiile problemei cu cercuri
//    - GasesteTur() = turul calului (euristica Warnsdorff)
// =====================================================================
public class InfoApp : MonoBehaviour
{
    class Tile
    {
        public string titlu, sub; public Color c;
        public Tile(string t, string s, Color col) { titlu = t; sub = s; c = col; }
    }
    class Tag { public Vector3 pos; public string text; public float sc; public int size = 44; public Color col = Color.white; public int ck; }   // ck: 0 = culoarea col, 1 = TXT (text tema), 2 = GOOD

    // ---------- culori (se schimba in ApplyTheme: tema dark / light) ----------
    Color BG, PANEL, DARK, GRAY, ACCENT, GOOD, BAD;
    Color TXT;    // textul principal: alb pe dark, aproape negru pe light
    Color BOX;    // fundalul panourilor mari (lista, pas cu pas, informatii)
    Color ROW;    // fundal pentru butoane "neselectate" (sertar, valori editabile)
    Color CODE;   // culoarea liniilor de cod din paginile de informatii
    bool light;   // true = tema luminoasa (se salveaza in PlayerPrefs)

    Tile[] tiles = {
        new Tile("Permutari", "Recursiv", new Color(0.55f, 0.36f, 0.96f)),
        new Tile("Permutari", "Iterativ", new Color(0.39f, 0.40f, 0.95f)),
        new Tile("Aranjamente", "Recursiv", new Color(0.93f, 0.28f, 0.60f)),
        new Tile("Aranjamente", "Iterativ", new Color(0.98f, 0.45f, 0.09f)),
        new Tile("Combinari", "Recursiv", new Color(0.06f, 0.72f, 0.51f)),
        new Tile("Combinari", "Iterativ", new Color(0.02f, 0.71f, 0.83f)),
        new Tile("Cercuri", "Puzzle 3D cu cifre 1-9", new Color(0.96f, 0.62f, 0.04f)),
        new Tile("Saritura calului", "Tur pe tabla, 3D", new Color(0.94f, 0.27f, 0.27f)),
        new Tile("Sudoku", "Joc + Backtracking", new Color(0.15f, 0.68f, 0.38f))
    };

    // ---------- stare generala ----------
    int cur = -1;   // -1 meniu, 0-7 probleme, 8 sudoku, 9 echipa, 10 aplicatii
    int n = 4, p = 2, startX = 1, startY = 1, speed = 3;
    float Anim { get { return 1.2f / speed; } }   // durata unui pas de animatie (mai mare viteza = mai mic)
    string msg = "";
    Camera cam;
    GameObject visualRoot;                         // radacina obiectelor 3D (se sterge la schimbarea ecranului)
    List<Tag> tags = new List<Tag>();

    // ---------- backtracking 1-6 ----------
    const int MAX = 300;                           // cate solutii se afiseaza maxim in lista
    StringBuilder sb;
    int count, N, P;                               // count = total solutii; N = valori posibile; P = lungimea stivei
    bool comb;                                     // true = combinari (conditie "crescator" in loc de "distinct")
    int[] st = new int[15];                        // stiva de backtracking st[1..P]
    string resHeader = "", resText = "";
    float scrollY;
    bool dragging, drawer;
    float drawerT;

    // ---------- ecran de start, sunet, buton inapoi ----------
    bool splash = true, mute, backReq;
    float splashT;
    AudioSource src;
    AudioClip clickClip, winClip, errClip;
    int sdHints;
    int infoIdx, infoFrom = -1;
    Texture2D logo;   // Assets/Resources/logo.png   // pagina "Informatii probleme" (cur == 11)

    // ---------- mod pas cu pas ----------
    bool stepMode, stepAuto, stepDone;
    int stepK, stepCount, stepFound;
    int[] stepSt = new int[15];
    List<string> stepLog = new List<string>();
    string stepLast = "";
    float stepTimer;

    // ---------- cercuri ----------
    List<int[]> sols;
    int solIdx;
    int[] ca = new int[10];
    bool[] cfolosit = new bool[10];
    bool cercPlay, cercWon;
    int[] pv = new int[10];
    int pSel = 1;
    static readonly float[] LX = { -0.8f, 1.5f, 3f, 4.5f, 6f, 7.5f, 9f, 10.5f, 12.8f };
    static readonly string[] LAB = { "A", "B", "C", "D", "E", "F", "G", "H", "I" };

    // ---------- sudoku ----------
    int[,] sdG = new int[9, 9];                    // tabla curenta (ce vede jucatorul)
    int[,] sdSol = new int[9, 9];                  // solutia completa (pentru verificare si indicii)
    bool[,] sdFix = new bool[9, 9];                // casute date de la inceput (nu se pot modifica)
    int sX = -1, sY = -1, sdLevel = 0;
    bool sdInit, sdSolving, sdWrong, sdWon;
    float sdTime;
    string sdMsg = "";
    int[] ppf = { 1, 5, 20, 100, 500, 3000 };      // pasi de backtracking pe cadru, in functie de viteza

    // ---------- tastatura numerica (introdus valori) ----------
    bool padOpen;                    // fereastra cu tastatura e deschisa?
    string padTitle = "", padBuf = "";   // titlul si cifrele tastate
    int padId, padMin, padMax;       // padId = ce valoare editam (0 n, 1 p/k, 2 viteza, 3 startX, 4 startY, 5 solutia)

    // ---------- saritura calului: START / STOP ----------
    bool calRun;      // true = calul se misca; false = oprit (STOP) sau inca neinceput
    bool calDone;     // turul s-a terminat
    bool calReady;    // tabla si turul sunt pregatite (butonul START are efect)
    bool calAuto;     // la urmatorul Refresh pornim direct (ALT TUR / REIA)
    int calStep, calTotal;

    // ---------- GUI ----------
    float s, W, H;
    bool inited;
    GUIStyle lbl, listStyle;
    Dictionary<Color, GUIStyle> styles = new Dictionary<Color, GUIStyle>();

    // Start(): ruleaza o data. Fixeaza orientarea landscape, incarca logo-ul,
    // creeaza sursa audio si cele 3 sunete (generate din cod) si pregateste camera.
    void Start()
    {
        Screen.orientation = ScreenOrientation.LandscapeLeft;
        light = PlayerPrefs.GetInt("light", 0) == 1;   // tema salvata (implicit dark)
        ApplyTheme();
        if (logo == null) logo = Resources.Load<Texture2D>("logo");
        if (src == null)
        {
            mute = PlayerPrefs.GetInt("mute", 0) == 1;
            src = gameObject.AddComponent<AudioSource>();
            clickClip = Tone(new[] { 880f }, 0.07f);
            winClip = Tone(new[] { 523f, 659f, 784f, 1047f }, 0.16f);
            errClip = Tone(new[] { 170f }, 0.2f);
        }
        cam = Camera.main;
        if (cam == null) cam = FindAnyObjectByType<Camera>();
        if (cam == null)
        {
            GameObject go = new GameObject("Main Camera");
            cam = go.AddComponent<Camera>();
            go.tag = "MainCamera";
        }
        cam.clearFlags = CameraClearFlags.SolidColor;
        cam.backgroundColor = BG;
    }

    // ---------- TEMA (dark / light) ----------
    // ApplyTheme(): seteaza toate culorile aplicatiei dupa tema aleasa. Stilurile rotunjite
    // sunt retinute dupa culoare, deci cache-ul se goleste ca sa se refaca cu noile culori.
    void ApplyTheme()
    {
        if (light)
        {
            BG = new Color(0.94f, 0.95f, 0.98f); PANEL = new Color(0.85f, 0.87f, 0.95f);
            DARK = new Color(0.38f, 0.42f, 0.68f); GRAY = new Color(0.33f, 0.36f, 0.52f);
            ACCENT = new Color(0.45f, 0.22f, 0.80f); GOOD = new Color(0.04f, 0.52f, 0.26f);
            BAD = new Color(0.80f, 0.14f, 0.14f); TXT = new Color(0.08f, 0.09f, 0.18f);
            BOX = new Color(0.99f, 0.99f, 1f); ROW = new Color(0.78f, 0.81f, 0.92f);
            CODE = new Color(0.12f, 0.22f, 0.62f);
        }
        else
        {
            BG = new Color(0.06f, 0.07f, 0.13f); PANEL = new Color(0.11f, 0.12f, 0.21f);
            DARK = new Color(0.22f, 0.24f, 0.40f); GRAY = new Color(0.65f, 0.68f, 0.82f);
            ACCENT = new Color(0.75f, 0.60f, 1f); GOOD = new Color(0.30f, 1f, 0.60f);
            BAD = new Color(1f, 0.38f, 0.38f); TXT = Color.white;
            BOX = new Color(0.09f, 0.10f, 0.18f); ROW = new Color(0.16f, 0.17f, 0.30f);
            CODE = new Color(0.65f, 0.71f, 0.99f);
        }
        foreach (var kv in styles)
        {
            Destroy(kv.Value.normal.background); Destroy(kv.Value.hover.background); Destroy(kv.Value.active.background);
        }
        styles.Clear();
        if (listStyle != null) listStyle.normal.textColor = TXT;
        if (cam != null) cam.backgroundColor = BG;
    }

    // ToggleTheme(): schimba intre dark si light si salveaza alegerea. La ecranele 3D
    // reface scena, ca tabla si etichetele sa primeasca culorile noi.
    void ToggleTheme()
    {
        light = !light;
        PlayerPrefs.SetInt("light", light ? 1 : 0);
        PlayerPrefs.Save();
        ApplyTheme();
        if (cur == 6 || cur == 7) Refresh();
    }

    // Hex(): culoare -> "RRGGBB", pentru etichetele <color=#...> din textul formatat.
    string Hex(Color c) { return ColorUtility.ToHtmlStringRGB(c); }

    // DrawThemeBtn(): butonul rapid DARK/LIGHT (meniu si paginile despre proiect).
    // In restul ecranelor tema se schimba din sertarul lateral.
    void DrawThemeBtn()
    {
        if (Btn(new Rect(W - 176, 20, 84, 56), light ? "LIGHT" : "DARK", DARK, 20)) ToggleTheme();
        Lbl(new Rect(W - 184, 78, 100, 22), "Tema", 16, GRAY, FontStyle.Normal, TextAnchor.UpperCenter);
    }

    // ---------- TASTATURA NUMERICA (tastezi tu valoarea) ----------
    // OpenPad(): deschide fereastra cu tastatura pentru o valoare (id = care variabila).
    // Se apeleaza cand apesi pe "N = 4", "Start X = 1" etc.
    void OpenPad(string name, int id, int v, int min, int max)
    {
        padOpen = true; padTitle = name; padId = id; padMin = min; padMax = max; padBuf = "";
    }

    // ApplyPad(): aplica numarul tastat (taiat la intervalul permis) si reface problema.
    // Viteza nu cere refacere; la Sudoku nu refacem nimic (ar opri jocul).
    void ApplyPad()
    {
        int v;
        if (!int.TryParse(padBuf, out v)) { padOpen = false; return; }
        v = Mathf.Clamp(v, padMin, padMax);
        switch (padId)
        {
            case 0: n = v; if (p > n) p = n; if (cur == 7) { startX = Mathf.Min(startX, n); startY = Mathf.Min(startY, n); } break;
            case 1: p = v; break;
            case 2: speed = v; break;
            case 3: startX = v; break;
            case 4: startY = v; break;
            case 5: solIdx = v - 1; break;
        }
        padOpen = false;
        if (padId != 2 && cur != 8) Refresh();
    }

    // DrawPad(): fereastra modala cu tastatura 0-9 (C = sterge tot, < = sterge o cifra),
    // ANULEAZA si OK. Merge si cu tastatura fizica (vezi HandleKeys).
    void DrawPad()
    {
        Fill(new Rect(0, 0, W, H), new Color(0, 0, 0, 0.65f));
        float bw = 420, bh = 580, bx = (W - bw) / 2f, by = (H - bh) / 2f;
        GUI.Box(new Rect(bx, by, bw, bh), GUIContent.none, Rounded(PANEL));
        Lbl(new Rect(bx + 24, by + 16, bw - 48, 46), "Introdu " + padTitle, 34, TXT, FontStyle.Bold, TextAnchor.MiddleCenter);
        Lbl(new Rect(bx + 24, by + 62, bw - 48, 30), "Interval: " + padMin + " - " + padMax, 22, GRAY, FontStyle.Normal, TextAnchor.MiddleCenter);
        GUI.Box(new Rect(bx + 30, by + 100, bw - 60, 72), GUIContent.none, Rounded(BOX));
        Lbl(new Rect(bx + 30, by + 100, bw - 60, 72), padBuf + "_", 52, GOOD, FontStyle.Bold, TextAnchor.MiddleCenter);

        string[] keys = { "1", "2", "3", "4", "5", "6", "7", "8", "9", "C", "0", "<" };
        for (int i = 0; i < 12; i++)
        {
            Rect kr = new Rect(bx + 24 + (i % 3) * 128, by + 190 + (i / 3) * 70, 116, 62);
            if (Btn(kr, keys[i], DARK, 30))
            {
                if (keys[i] == "C") padBuf = "";
                else if (keys[i] == "<") { if (padBuf.Length > 0) padBuf = padBuf.Substring(0, padBuf.Length - 1); }
                else if (padBuf.Length < 3) padBuf += keys[i];
            }
        }
        if (Btn(new Rect(bx + 24, by + 484, 178, 56), "ANULEAZA", DARK, 24)) padOpen = false;
        if (Btn(new Rect(bx + 218, by + 484, 178, 56), "OK", new Color(0.15f, 0.68f, 0.38f), 30)) ApplyPad();
    }

    // HandleKeys(): tastatura fizica (emulator, tastatura Bluetooth). Cand fereastra cu
    // tastatura e deschisa: cifre, Backspace, Enter. La Sudoku: cifre 1-9 in celula
    // selectata, 0 / Backspace sterge, sagetile muta selectia. La Cercuri (JOACA TU):
    // cifrele se pun pe litera selectata.
    void HandleKeys(Event ev)
    {
        if (ev.type != EventType.KeyDown) return;
        int d = (ev.character >= '0' && ev.character <= '9') ? ev.character - '0' : -1;
        bool bs = ev.keyCode == KeyCode.Backspace || ev.keyCode == KeyCode.Delete;
        bool enter = ev.keyCode == KeyCode.Return || ev.keyCode == KeyCode.KeypadEnter;

        if (padOpen)
        {
            if (d >= 0) { if (padBuf.Length < 3) padBuf += d.ToString(); }
            else if (bs) { if (padBuf.Length > 0) padBuf = padBuf.Substring(0, padBuf.Length - 1); }
            else if (enter) ApplyPad();
            else return;
            ev.Use();
            return;
        }
        if (drawer) return;

        if (cur == 8 && sdInit)
        {
            if (ev.keyCode == KeyCode.LeftArrow) { if (sX < 0) { sX = 0; sY = 0; } else if (sX > 0) sX--; }
            else if (ev.keyCode == KeyCode.RightArrow) { if (sX < 0) { sX = 0; sY = 0; } else if (sX < 8) sX++; }
            else if (ev.keyCode == KeyCode.UpArrow) { if (sX < 0) { sX = 0; sY = 0; } else if (sY > 0) sY--; }
            else if (ev.keyCode == KeyCode.DownArrow) { if (sX < 0) { sX = 0; sY = 0; } else if (sY < 8) sY++; }
            else if (d >= 1) SudSetVal(d);
            else if (d == 0 || bs) SudSetVal(0);
            else return;
            ev.Use();
        }
        else if (cur == 6 && cercPlay)
        {
            if (d >= 1) { pv[pSel] = d; pSel = pSel % 9 + 1; }
            else if (d == 0 || bs) pv[pSel] = 0;
            else return;
            ev.Use();
        }
    }

    // ---------- sunete generate din cod (fara fisiere audio) ----------
    // Tone(): construieste un AudioClip din unde sinus. Fiecare frecventa din
    // vector devine o nota de durata segDur, cu un invelis care scade in timp.
    AudioClip Tone(float[] freqs, float segDur)
    {
        int rate = 22050;
        int segN = (int)(rate * segDur);
        float[] data = new float[segN * freqs.Length];
        for (int f = 0; f < freqs.Length; f++)
            for (int i = 0; i < segN; i++)
            {
                float t = i / (float)rate;
                float env = Mathf.Exp(-6f * i / segN) * Mathf.Min(1f, i / 100f);
                data[f * segN + i] = Mathf.Sin(2f * Mathf.PI * freqs[f] * t) * env * 0.35f;
            }
        AudioClip clip = AudioClip.Create("tone", data.Length, 1, rate, false);
        clip.SetData(data, 0);
        return clip;
    }

    // Sfx(): reda un sunet, doar daca sunetul nu e oprit (mute).
    void Sfx(AudioClip c)
    {
        if (!mute && c != null && src != null) src.PlayOneShot(c);
    }

    // ---------- butonul Inapoi (Android) ----------
    // BackPressed(): intoarce true daca s-a apasat Escape / Inapoi (merge cu ambele sisteme de input).
    bool BackPressed()
    {
        bool r = false;
#if ENABLE_INPUT_SYSTEM
        var kb = UnityEngine.InputSystem.Keyboard.current;
        if (kb != null && kb.escapeKey.wasPressedThisFrame) r = true;
#endif
#if ENABLE_LEGACY_INPUT_MANAGER
        if (Input.GetKeyDown(KeyCode.Escape)) r = true;
#endif
        return r;
    }

    // GoBack(): comportamentul butonului Inapoi: inchide splash-ul, apoi sertarul,
    // apoi revine la meniu, iar din meniu iese din aplicatie.
    void GoBack()
    {
        if (splash) { splash = false; return; }
        if (padOpen) { padOpen = false; return; }
        if (drawer) { drawer = false; return; }
        if (cur >= 0) { ClearVisual(); cur = -1; return; }
        Application.Quit();
    }

    // ---------- ecran de start animat ----------
    // DrawSplash(): ecranul de pornire. Logo-ul creste, apoi apar pe rand titlul,
    // subtitlul si numele echipei (fade in dupa timpul splashT). O atingere il inchide.
    void DrawSplash()
    {
        Fill(new Rect(0, 0, W, H), BG);
        float t = splashT;

        // logo-ul echipei: apare cu un mic efect de crestere
        float aL = Mathf.Clamp01(t / 0.7f);
        float ease = 1f - Mathf.Pow(1f - aL, 3f);
        if (logo != null)
        {
            float ls = 260f * (0.6f + 0.4f * ease);
            Rect lr = new Rect(W / 2f - ls / 2f, 70 + (260f - ls) / 2f, ls, ls);
            GUI.color = new Color(1, 1, 1, aL);
            GUI.DrawTexture(lr, logo, ScaleMode.ScaleToFit, true);
            GUI.color = Color.white;
        }
        else
        {
            // daca logo.png lipseste din Resources, desenam patratele colorate
            float size = 44, gap = 14;
            float total = 9 * size + 8 * gap;
            for (int i = 0; i < 9; i++)
            {
                float a = Mathf.Clamp01((t - 0.12f * i) / 0.4f);
                float sz = size * a;
                float cx = (W - total) / 2f + i * (size + gap) + size / 2f;
                GUI.Box(new Rect(cx - sz / 2f, 200 - sz / 2f, sz, sz), GUIContent.none, Rounded(tiles[i].c));
            }
        }

        float a1 = Mathf.Clamp01((t - 0.8f) / 0.7f);
        string ah = ((int)(a1 * 255)).ToString("X2");
        Lbl(new Rect(0, 345 + (1f - a1) * 25, W, 90),
            "<color=#" + Hex(TXT) + ah + ">BACK</color><color=#2DB36B" + ah + ">TRACKERS</color>",
            70, TXT, FontStyle.Bold, TextAnchor.UpperCenter);

        float a2 = Mathf.Clamp01((t - 1.5f) / 0.6f);
        Lbl(new Rect(0, 432, W, 40), "Proiect Info  •  Algoritmi Backtracking", 30, new Color(GRAY.r, GRAY.g, GRAY.b, a2), FontStyle.Normal, TextAnchor.UpperCenter);
        float a3 = Mathf.Clamp01((t - 2.0f) / 0.6f);
        Lbl(new Rect(0, 485, W, 40), "Razvan  •  Mario  •  Bogdan  •  Raisa", 28, new Color(ACCENT.r, ACCENT.g, ACCENT.b, a3), FontStyle.Bold, TextAnchor.UpperCenter);
        if (t > 2.6f)
            Lbl(new Rect(0, H - 80, W, 40), "Atinge ecranul pentru a incepe", 26, new Color(1, 1, 1, 0.5f + 0.5f * Mathf.Sin(t * 4f)), FontStyle.Normal, TextAnchor.UpperCenter);

        Event e = Event.current;
        if (e.type == EventType.MouseUp && t > 0.5f) splash = false;
    }

    // DrawMute(): butonul ON/OFF pentru sunet (colt dreapta sus); salveaza alegerea in PlayerPrefs.
    void DrawMute()
    {
        Color c = mute ? new Color(0.45f, 0.20f, 0.25f) : new Color(0.15f, 0.50f, 0.35f);
        if (Btn(new Rect(W - 84, 20, 64, 56), mute ? "OFF" : "ON", c, 22))
        {
            mute = !mute;
            PlayerPrefs.SetInt("mute", mute ? 1 : 0);
            PlayerPrefs.Save();
        }
        Lbl(new Rect(W - 96, 78, 88, 22), "Sunet", 16, GRAY, FontStyle.Normal, TextAnchor.UpperCenter);
    }

    // Fmt(): transforma secunde in text mm:ss (pentru cronometrul Sudoku).
    string Fmt(float t)
    {
        int sec = (int)t;
        return (sec / 60).ToString("00") + ":" + (sec % 60).ToString("00");
    }

    // BestTime(): cel mai bun timp salvat pentru un nivel de Sudoku (0 = nu exista).
    float BestTime(int lvl) { return PlayerPrefs.GetFloat("sdbest" + lvl, 0f); }

    // LineMat(): material pentru LineRenderer; incearca mai multe shadere, pentru ca
    // unele pot lipsi din build-ul Android.
    Material LineMat()
    {
        Shader sh = Shader.Find("Sprites/Default");
        if (sh == null) sh = Shader.Find("Unlit/Color");
        if (sh == null) sh = Shader.Find("Hidden/Internal-Colored");
        return new Material(sh);
    }

    // Buzz(): vibratie scurta pe Android (la victorie).
    void Buzz()
    {
#if UNITY_ANDROID && !UNITY_EDITOR
        Handheld.Vibrate();
#endif
    }

    // Scale(): factorul de scalare al interfetei. Designul e facut pentru 1100x720,
    // iar acest factor il adapteaza la orice rezolutie de telefon.
    float Scale() { return Mathf.Min(Screen.height / 720f, Screen.width / 1100f); }

    // Update(): ruleaza in fiecare cadru. Se ocupa de: animatia sertarului, inchiderea
    // automata a splash-ului, butonul Inapoi, cronometrul Sudoku, modul AUTO de la
    // PAS CU PAS si de pozitia camerei (la ecranele 3D lasa loc panoului din stanga).
    void Update()
    {
        drawerT = Mathf.MoveTowards(drawerT, drawer ? 1f : 0f, Time.deltaTime * 5f);
        if (splash) { splashT += Time.deltaTime; if (splashT > 4.5f) splash = false; }
        bool back = BackPressed() || backReq;
        backReq = false;
        if (back) GoBack();
        if (cur == 8 && sdInit && !sdSolving && !sdWon) sdTime += Time.deltaTime;

        // modul AUTO: apeleaza StepOnce() la intervale regulate (guard evita bucla infinita)
        if (cur >= 0 && cur < 6 && stepMode && stepAuto && !stepDone)
        {
            stepTimer += Time.deltaTime;
            float iv = Anim * 0.35f;
            int guard = 0;
            while (stepTimer >= iv && guard++ < 20) { stepTimer -= iv; StepOnce(); }
        }

        if (cam == null) Start();
        if (cam == null) return;
        float sc = Scale();
        if (cur == 6 || cur == 7)
        {
            float f = 400f * sc / Screen.width;
            cam.rect = new Rect(f, 0, 1 - f, 1);
            if (cur == 6) cam.orthographicSize = Mathf.Max(3.5f, 9f / cam.aspect);
        }
        else cam.rect = new Rect(0, 0, 1, 1);
    }

    // ---------- helpers de desen ----------
    // Round(): genereaza o textura 64x64 cu colturi rotunjite (anti-aliasing pe margine).
    Texture2D Round(Color col, int r)
    {
        int S = 64;
        var t = new Texture2D(S, S, TextureFormat.RGBA32, false);
        t.filterMode = FilterMode.Bilinear;
        for (int y = 0; y < S; y++)
            for (int x = 0; x < S; x++)
            {
                float dx = Mathf.Max(0, r - Mathf.Min(x, S - 1 - x));
                float dy = Mathf.Max(0, r - Mathf.Min(y, S - 1 - y));
                float d = Mathf.Sqrt(dx * dx + dy * dy);
                float a = Mathf.Clamp01(r - d + 0.5f);
                t.SetPixel(x, y, new Color(col.r, col.g, col.b, col.a * a));
            }
        t.Apply();
        return t;
    }

    // Rounded(): da un GUIStyle cu fundal rotunjit de culoarea ceruta (normal / hover / apasat).
    // Stilurile se retin in dictionarul "styles", ca sa nu se recreeze texturile la fiecare cadru.
    GUIStyle Rounded(Color c)
    {
        GUIStyle g;
        if (styles.TryGetValue(c, out g)) return g;
        g = new GUIStyle();
        g.normal.background = Round(c, 18);
        g.hover.background = Round(new Color(c.r * 1.15f, c.g * 1.15f, c.b * 1.15f, c.a), 18);
        g.active.background = Round(new Color(c.r * 0.75f, c.g * 0.75f, c.b * 0.75f, c.a), 18);
        g.border = new RectOffset(18, 18, 18, 18);
        g.alignment = TextAnchor.MiddleCenter;
        g.fontStyle = FontStyle.Bold;
        g.wordWrap = true;
        // pe un fundal foarte deschis (tema light) textul butonului devine inchis
        Color tcol = (c.r * 0.299f + c.g * 0.587f + c.b * 0.114f > 0.72f) ? new Color(0.08f, 0.09f, 0.18f) : Color.white;
        g.normal.textColor = g.hover.textColor = g.active.textColor = tcol;
        styles[c] = g;
        return g;
    }

    // Btn(): deseneaza un buton rotunjit; reda sunetul de click si intoarce true cand e apasat.
    bool Btn(Rect r, string t, Color c, int size = 30)
    {
        GUIStyle g = Rounded(c);
        g.fontSize = size;
        bool hit = GUI.Button(r, t, g);
        if (hit) Sfx(clickClip);
        return hit;
    }

    // Lbl(): scrie text (cu suport pentru <color> si <b>) cu marime, culoare si aliniere alese.
    void Lbl(Rect r, string t, int size, Color col, FontStyle fs = FontStyle.Normal, TextAnchor a = TextAnchor.UpperLeft)
    {
        lbl.fontSize = size; lbl.fontStyle = fs; lbl.alignment = a; lbl.normal.textColor = col;
        GUI.Label(r, t, lbl);
    }

    // Fill(): umple un dreptunghi cu o culoare plina.
    void Fill(Rect r, Color c)
    {
        GUI.color = c;
        GUI.DrawTexture(r, Texture2D.whiteTexture);
        GUI.color = Color.white;
    }

    // Step(): control "nume = valoare  [-] [+]". Modifica v intre min si max
    // si intoarce true daca valoarea s-a schimbat. Muta y mai jos cu un rand.
    // Apasand pe "nume = valoare" se deschide tastatura numerica (OpenPad), ca sa
    // tastezi direct numarul dorit; id spune ce variabila se modifica (vezi ApplyPad).
    bool Step(ref float y, string name, ref int v, int min, int max, int id)
    {
        bool ch = false;
        if (Btn(new Rect(24, y, 170, 56), name + " = " + v, ROW, 26)) OpenPad(name, id, v, min, max);
        if (Btn(new Rect(200, y, 80, 56), "-", DARK, 34) && v > min) { v--; ch = true; }
        if (Btn(new Rect(290, y, 80, 56), "+", DARK, 34) && v < max) { v++; ch = true; }
        y += 68;
        return ch;
    }

    // Init(): creeaza stilurile de text la primul OnGUI (GUI.skin exista doar in OnGUI).
    void Init()
    {
        if (inited) return;
        inited = true;
        lbl = new GUIStyle(GUI.skin.label); lbl.wordWrap = true; lbl.richText = true;
        listStyle = new GUIStyle(GUI.skin.label); listStyle.fontSize = 30; listStyle.wordWrap = true;
        listStyle.normal.textColor = TXT;
    }

    // ---------- OnGUI ----------
    // OnGUI(): functia principala de desen. Seteaza scalarea, apoi alege ecranul:
    // splash, meniu (cur < 0), pagini de informatii (cur >= 9) sau ecran de joc/problema.
    // La final deseneaza hamburgerul, butonul de sunet si sertarul lateral.
    void OnGUI()
    {
        Init();
        s = Scale();
        GUI.matrix = Matrix4x4.Scale(new Vector3(s, s, 1));
        W = Screen.width / s; H = Screen.height / s;
        Event ev = Event.current;
        if (ev.type == EventType.KeyDown && ev.keyCode == KeyCode.Escape) backReq = true;
        if (splash) { DrawSplash(); return; }
        HandleKeys(ev);                       // tastatura fizica (cifre, sageti, Enter)
        GUI.enabled = !drawer && !padOpen;    // cat timp tastatura numerica e deschisa, restul e blocat

        if (cur < 0) DrawMenu();
        else if (cur >= 9) DrawInfo();
        else DrawPlay();

        DrawBurger();
        DrawMute();
        if (cur < 0 || cur == 9 || cur == 10) DrawThemeBtn();
        GUI.enabled = true;
        DrawDrawer();
        if (padOpen) DrawPad();               // fereastra cu tastatura numerica (deasupra la tot)
    }

    // DrawMenu(): meniul principal, o grila 3x3 cu cele 9 probleme. Apasarea unei
    // casute apeleaza Open(i).
    void DrawMenu()
    {
        Fill(new Rect(0, 0, W, H), BG);
        if (logo != null) GUI.DrawTexture(new Rect(W / 2f - 400, 8, 100, 100), logo, ScaleMode.ScaleToFit, true);
        Lbl(new Rect(0, 20, W, 70), "Algoritmi Backtracking", 52, TXT, FontStyle.Bold, TextAnchor.UpperCenter);
        Lbl(new Rect(0, 85, W, 40), "Backtrackers  •  Razvan, Mario, Bogdan si Raisa", 24, GRAY, FontStyle.Normal, TextAnchor.UpperCenter);

        int cols = 3; float gap = 20, m = 60, top = 140;
        float cw = (W - 2 * m - (cols - 1) * gap) / cols;
        float ch = (H - top - 30 - 2 * gap) / 3f;

        for (int i = 0; i < 9; i++)
        {
            Rect rc = new Rect(m + (i % cols) * (cw + gap), top + (i / cols) * (ch + gap), cw, ch);
            if (Btn(rc, tiles[i].titlu, tiles[i].c, 32)) Open(i);

            string nr = (i < 7) ? "VIII." + (i + 1) : (i == 7 ? "IX.1" : "Extra");
            Lbl(new Rect(rc.x + 18, rc.y + 12, 140, 36), nr, 22, new Color(1, 1, 1, 0.75f), FontStyle.Bold);
            Lbl(new Rect(rc.x + 8, rc.yMax - 50, cw - 16, 44), tiles[i].sub, 22, new Color(1, 1, 1, 0.85f), FontStyle.Normal, TextAnchor.MiddleCenter);
        }
    }

    // Open(): intra intr-o problema (indexul din tiles). Ajusteaza valorile (n, start)
    // la limitele problemei, genereaza un Sudoku daca nu exista, apoi apeleaza Refresh().
    void Open(int i)
    {
        cur = i; msg = ""; scrollY = 0;
        if (i == 7) { n = Mathf.Clamp(n, 5, 8); startX = Mathf.Clamp(startX, 1, n); startY = Mathf.Clamp(startY, 1, n); }
        if (i == 8 && !sdInit) NewSudoku();
        if (p > n) p = n;
        Refresh();
    }

    // Refresh(): reface continutul problemei curente dupa orice schimbare de parametri:
    //  0-5 = recalculeaza lista (Compute) sau reporneste pas cu pas (StepInit)
    //  6   = construieste solutiile cercurilor si porneste animatia
    //  7   = porneste animatia calului
    void Refresh()
    {
        ClearVisual();
        scrollY = 0; msg = "";
        if (cur < 6) { if (stepMode) StepInit(); else Compute(); }
        else if (cur == 6)
        {
            if (sols == null) BuildSols();
            solIdx = Mathf.Clamp(solIdx, 0, Mathf.Max(0, sols.Count - 1));
            StartCoroutine(CercuriAnim());
        }
        else if (cur == 7)
        {
            // calul sta pe loc pana apesi START (afara de ALT TUR / REIA, care pornesc direct)
            calRun = calAuto; calAuto = false; calDone = false; calReady = false; calStep = 0; calTotal = 0;
            StartCoroutine(CalAnim());
        }
    }

    // ClearVisual(): opreste toate animatiile (corutinele) si sterge obiectele 3D
    // si etichetele, ca ecranul urmator sa porneasca curat.
    void ClearVisual()
    {
        StopAllCoroutines();
        sdSolving = false;
        if (visualRoot) Destroy(visualRoot);
        tags.Clear();
    }

    // ---------- ecranele cu panou (0-8) ----------
    // DrawPlay(): ecranul unei probleme. Panoul din stanga (400 px) contine butoanele
    // si controalele specifice fiecarei probleme; zona din dreapta arata rezultatul
    // (lista, pas cu pas, Sudoku sau scena 3D). Daca vreun control s-a schimbat (ch),
    // la final apeleaza Refresh().
    void DrawPlay()
    {
        bool vis = (cur == 6 || cur == 7);
        if (!vis) Fill(new Rect(0, 0, W, H), BG);
        Fill(new Rect(0, 0, 400, H), PANEL);

        if (Btn(new Rect(100, 20, 200, 56), "<  Meniu", DARK, 28))
        {
            ClearVisual(); cur = -1; return;
        }

        if (Btn(new Rect(312, 20, 68, 56), "INFO", new Color(0.36f, 0.42f, 0.90f), 20))
        {
            ClearVisual(); infoFrom = cur; infoIdx = cur; cur = 11; scrollY = 0; return;
        }

        Color tc = tiles[cur].c;
        Lbl(new Rect(24, 92, 352, 50), tiles[cur].titlu, 38, tc, FontStyle.Bold);
        Lbl(new Rect(24, 138, 352, 36), tiles[cur].sub, 24, GRAY);

        float y = 196;
        bool ch = false;

        if (cur < 6)
        {
            if (Btn(new Rect(24, y, 170, 52), "LISTA", stepMode ? DARK : tc, 24) && stepMode) { stepMode = false; ch = true; }
            if (Btn(new Rect(206, y, 170, 52), "PAS CU PAS", stepMode ? tc : DARK, 22) && !stepMode) { stepMode = true; ch = true; }
            y += 66;

            if (Step(ref y, "N", ref n, 1, 9, 0)) { if (p > n) p = n; ch = true; }
            if (cur >= 2 && Step(ref y, (cur <= 3) ? "P" : "K", ref p, 1, n, 1)) ch = true;

            if (stepMode)
            {
                Step(ref y, "Viteza", ref speed, 1, 6, 2);
                if (Btn(new Rect(24, y, 352, 56), "PAS  >", tc, 28)) StepOnce();
                y += 62;
                if (Btn(new Rect(24, y, 352, 56), stepAuto ? "PAUZA" : "AUTO", DARK, 28)) { if (!stepDone) stepAuto = !stepAuto; }
                y += 62;
                if (Btn(new Rect(24, y, 352, 56), "RESET", DARK, 28)) StepInit();
            }
            else
            {
                Lbl(new Rect(24, y + 10, 352, 120), "Apasa + / - si lista se recalculeaza singura.\nTrage cu degetul ca sa derulezi.\nIncearca PAS CU PAS ca sa vezi backtracking-ul.", 22, GRAY);
            }
        }
        else if (cur == 6)
        {
            if (Btn(new Rect(24, y, 170, 52), "ANIMATIE", cercPlay ? DARK : tc, 22) && cercPlay) { cercPlay = false; ch = true; }
            if (Btn(new Rect(206, y, 170, 52), "JOACA TU", cercPlay ? tc : DARK, 22) && !cercPlay) { cercPlay = true; System.Array.Clear(pv, 0, 10); pSel = 1; cercWon = false; ch = true; }
            y += 66;

            if (!cercPlay)
            {
                if (sols != null && sols.Count > 0)
                {
                    if (Btn(new Rect(24, y, 352, 44), "Solutia " + (solIdx + 1) + " / " + sols.Count + "   (tasteaza)", ROW, 26))
                        OpenPad("Solutia", 5, solIdx + 1, 1, sols.Count);
                    y += 52;
                    Lbl(new Rect(24, y, 352, 40), "Suma din fiecare cerc = " + (sols[solIdx][1] + sols[solIdx][2]), 24, GRAY);
                    y += 46;
                    if (Btn(new Rect(24, y, 165, 60), "<  Ant.", DARK, 28)) { solIdx = (solIdx + sols.Count - 1) % sols.Count; ch = true; }
                    if (Btn(new Rect(211, y, 165, 60), "Urm.  >", tc, 28)) { solIdx = (solIdx + 1) % sols.Count; ch = true; }
                    y += 76;
                    if (Btn(new Rect(24, y, 352, 56), "Reia animatia", DARK, 28)) ch = true;
                    y += 70;
                }
                Step(ref y, "Viteza", ref speed, 1, 6, 2);
            }
            else
            {
                Lbl(new Rect(24, y, 352, 130), "Pune cifrele 1-9 (fara repetari) astfel incat suma din fiecare cerc sa fie aceeasi. Apasa o litera, apoi o cifra.", 22, GRAY);
                y += 136;
                if (Btn(new Rect(24, y, 352, 56), "GOLESTE TOT", DARK, 26)) { System.Array.Clear(pv, 0, 10); pSel = 1; cercWon = false; }
                y += 66;
                if (Btn(new Rect(24, y, 352, 56), "ARATA SOLUTIA", DARK, 26) && sols.Count > 0)
                {
                    for (int i = 1; i <= 9; i++) pv[i] = sols[solIdx][i];
                }
            }
        }
        else if (cur == 7)
        {
            if (Step(ref y, "Tabla", ref n, 5, 8, 0)) { startX = Mathf.Min(startX, n); startY = Mathf.Min(startY, n); ch = true; }
            if (Step(ref y, "Start X", ref startX, 1, n, 3)) ch = true;
            if (Step(ref y, "Start Y", ref startY, 1, n, 4)) ch = true;
            Step(ref y, "Viteza", ref speed, 1, 6, 2);

            // START: porneste (sau reia) turul; daca turul s-a terminat, il porneste de la capat
            Color cGo = calRun ? DARK : new Color(0.15f, 0.68f, 0.38f);
            Color cStop = calRun ? new Color(0.85f, 0.25f, 0.25f) : DARK;
            if (Btn(new Rect(24, y, 170, 56), "START", cGo, 28) && !calRun)
            {
                if (calDone) { calAuto = true; ch = true; }
                else if (calReady) calRun = true;
            }
            // STOP: opreste calul pe loc; START continua de unde a ramas
            if (Btn(new Rect(206, y, 170, 56), "STOP", cStop, 28) && calRun) calRun = false;
            y += 68;
            // ALT TUR: alt traseu aleator din acelasi start, pornit direct
            if (Btn(new Rect(24, y, 352, 52), "ALT TUR", tc, 26)) { calAuto = true; ch = true; }
        }
        else if (cur == 8)
        {
            string[] lv = { "Usor", "Mediu", "Greu" };
            for (int k = 0; k < 3; k++)
                if (Btn(new Rect(24 + k * 122, y, 108, 48), lv[k], sdLevel == k ? tc : DARK, 22) && sdLevel != k) { sdLevel = k; NewSudoku(); }
            y += 60;
            if (Btn(new Rect(24, y, 352, 56), "JOC NOU", tc, 28)) NewSudoku();
            y += 64;
            if (Btn(new Rect(24, y, 352, 56), "INDICIU", DARK, 28)) SudHint();
            y += 64;
            if (Btn(new Rect(24, y, 352, 56), "VERIFICA", DARK, 28)) SudVerify();
            y += 64;
            if (Btn(new Rect(24, y, 352, 56), sdSolving ? "OPRESTE" : "REZOLVA (BACKTRACKING)", DARK, 22))
            {
                if (sdSolving) { StopAllCoroutines(); sdSolving = false; }
                else StartCoroutine(SudSolveAnim());
            }
            y += 64;
            Step(ref y, "Viteza", ref speed, 1, 6, 2);
            float bst = BestTime(sdLevel);
            Lbl(new Rect(24, H - 140, 352, 120), "Timp: " + Fmt(sdTime) + "\nRecord: " + (bst > 0f ? Fmt(bst) : "-") + "\n" + sdMsg, 22, ACCENT, FontStyle.Bold);
        }

        if (cur == 7 && calReady && !calDone)
            msg = calRun ? "Pas " + calStep + " / " + calTotal
                         : (calStep <= 1 ? "Apasa START.\nAtinge o casuta = start nou."
                                         : "Oprit la pasul " + calStep + " / " + calTotal + ".\nApasa START: continua.");
        if (vis && msg != "") Lbl(new Rect(24, H - 110, 352, 90), msg, 26, ACCENT, FontStyle.Bold);

        if (cur < 6) { if (stepMode) DrawStepMode(); else DrawList(); }
        else if (cur == 8) DrawSudokuUI();
        else
        {
            DrawTags();
            if (cur == 6 && cercPlay) DrawCercPlay();
            if (cur == 7) DrawPickers();
        }

        if (ch) Refresh();
    }

    // ---------- lista cu derulare prin atingere ----------
    // DrawList(): afiseaza lista de solutii (resText) intr-un panou. Derularea se face
    // manual: tragere cu degetul / rotita mouse-ului schimba scrollY, iar un grup GUI
    // taie textul care iese din panou.
    void DrawList()
    {
        Rect rr = new Rect(420, 20, W - 440, H - 40);
        GUI.Box(rr, GUIContent.none, Rounded(BOX));
        Lbl(new Rect(rr.x + 24, rr.y + 12, rr.width - 48, 56), resHeader, 34, ACCENT, FontStyle.Bold, TextAnchor.MiddleLeft);

        Rect lr = new Rect(rr.x, rr.y + 76, rr.width, rr.height - 92);
        float contentH = listStyle.CalcHeight(new GUIContent(resText), lr.width - 48) + 20;

        Event e = Event.current;
        if (!drawer && e.type == EventType.MouseDown && lr.Contains(e.mousePosition)) dragging = true;
        if (e.type == EventType.MouseUp) dragging = false;
        if (e.type == EventType.MouseDrag && dragging) { scrollY -= e.delta.y; e.Use(); }
        if (e.type == EventType.ScrollWheel && lr.Contains(e.mousePosition)) { scrollY += e.delta.y * 25; e.Use(); }
        scrollY = Mathf.Clamp(scrollY, 0, Mathf.Max(0, contentH - lr.height));

        GUI.BeginGroup(lr);
        GUI.Label(new Rect(24, -scrollY, lr.width - 48, contentH), resText, listStyle);
        GUI.EndGroup();
    }

    // ---------- modul PAS CU PAS ----------
    // DrawStepMode(): vizualizeaza stiva st[] ca niste casute (cea activa e colorata),
    // numarul de solutii/pasi, ultima solutie si jurnalul ultimilor pasi
    // (BACKTRACK = portocaliu, SOLUTIE = verde).
    void DrawStepMode()
    {
        Rect rr = new Rect(420, 20, W - 440, H - 40);
        GUI.Box(rr, GUIContent.none, Rounded(BOX));
        Lbl(new Rect(rr.x + 24, rr.y + 12, rr.width - 48, 50), "Stiva st[]   (k = " + Mathf.Max(stepK, 0) + ")", 34, ACCENT, FontStyle.Bold, TextAnchor.MiddleLeft);

        int cnt = Mathf.Max(1, P);
        float bs = Mathf.Min(70, (rr.width - 48 - (cnt - 1) * 10) / cnt);
        for (int i = 1; i <= P; i++)
        {
            Rect b = new Rect(rr.x + 24 + (i - 1) * (bs + 10), rr.y + 72, bs, bs);
            Color c = (i == stepK) ? tiles[cur].c : (i < stepK ? DARK : ROW);
            GUI.Box(b, GUIContent.none, Rounded(c));
            string v = (stepSt[i] > 0 && i <= stepK) ? stepSt[i].ToString() : "";
            Lbl(b, v, (int)(bs * 0.55f), Color.white, FontStyle.Bold, TextAnchor.MiddleCenter);
            Lbl(new Rect(b.x, b.yMax + 2, bs, 26), "k=" + i, 20, GRAY, FontStyle.Normal, TextAnchor.UpperCenter);
        }

        float y = rr.y + 72 + bs + 40;
        Lbl(new Rect(rr.x + 24, y, rr.width - 48, 34), "Solutii gasite: " + stepFound + "     Pasi: " + stepCount, 26, TXT, FontStyle.Bold);
        y += 40;
        if (stepLast != "") Lbl(new Rect(rr.x + 24, y, rr.width - 48, 34), "Ultima solutie: " + stepLast, 26, GOOD, FontStyle.Bold);
        y += 50;

        for (int i = 0; i < stepLog.Count; i++)
        {
            string t = stepLog[i];
            Color c = t.StartsWith("SOLUTIE") ? GOOD : (t.Contains("BACKTRACK") ? (light ? new Color(0.85f, 0.45f, 0.05f) : new Color(1f, 0.65f, 0.3f)) : TXT);
            c.a = 0.4f + 0.6f * (i + 1f) / stepLog.Count;
            Lbl(new Rect(rr.x + 24, y + i * 38, rr.width - 48, 36), t, 24, c);
        }
    }

    // StepInit(): reseteaza modul pas cu pas: golește stiva si jurnalul, pune k = 1.
    void StepInit()
    {
        N = n; P = (cur <= 1) ? n : p; comb = (cur == 4 || cur == 5);
        stepK = 1;
        for (int i = 0; i < stepSt.Length; i++) stepSt[i] = 0;
        stepLog.Clear(); stepFound = 0; stepCount = 0; stepLast = ""; stepDone = false; stepAuto = false; stepTimer = 0;
        StepLog("Start: k = 1");
    }

    // StepLog(): adauga o linie in jurnal; pastreaza doar ultimele 9.
    void StepLog(string t) { stepLog.Add(t); if (stepLog.Count > 9) stepLog.RemoveAt(0); }

    // StepValid(): aceeasi conditie ca Valid(), dar pe stiva modului pas cu pas.
    bool StepValid(int k)
    {
        if (comb) return stepSt[k] > stepSt[k - 1];
        for (int j = 1; j < k; j++) if (stepSt[j] == stepSt[k]) return false;
        return true;
    }

    // StepOnce(): executa UN SINGUR pas din algoritmul iterativ de backtracking:
    //  - daca mai sunt valori la pozitia k: incearca urmatoarea (st[k]++)
    //      * valida + ultima pozitie  => solutie gasita
    //      * valida + nu e ultima     => urca la k + 1
    //      * nevalida                 => incearca alta valoare la urmatorul pas
    //  - daca nu mai sunt valori: BACKTRACK (k--)
    //  - cand k ajunge 0, toate variantele au fost epuizate.
    void StepOnce()
    {
        if (stepDone) return;
        if (stepK < 1) { stepDone = true; stepAuto = false; StepLog("Gata! Backtracking a epuizat toate variantele."); return; }
        stepCount++;
        if (stepSt[stepK] < N)
        {
            stepSt[stepK]++;
            int v = stepSt[stepK];
            if (StepValid(stepK))
            {
                if (stepK == P)
                {
                    stepFound++;
                    var t = new StringBuilder();
                    for (int i = 1; i <= P; i++) t.Append(stepSt[i]).Append(' ');
                    stepLast = t.ToString();
                    StepLog("SOLUTIE: " + stepLast);
                }
                else
                {
                    stepK++; stepSt[stepK] = 0;
                    StepLog("st[" + (stepK - 1) + "] = " + v + " e bun -> trec la k = " + stepK);
                }
            }
            else StepLog("st[" + stepK + "] = " + v + " nu e valid, incerc urmatoarea");
        }
        else
        {
            StepLog("k = " + stepK + ": nu mai am valori -> BACKTRACK");
            stepSt[stepK] = 0; stepK--;
        }
    }

    // ---------- buton meniu + panou lateral ----------
    // DrawBurger(): butonul cu trei linii (stanga sus) care deschide sertarul lateral.
    void DrawBurger()
    {
        if (Btn(new Rect(20, 20, 64, 56), "", DARK)) drawer = true;
        for (int i = 0; i < 3; i++) Fill(new Rect(36, 34 + i * 13, 32, 5), Color.white);
    }

    // Go(): navigheaza din sertar: 0-8 deschid o problema, 9-11 paginile informative.
    void Go(int i)
    {
        drawer = false;
        if (i >= 9) { ClearVisual(); cur = i; scrollY = 0; msg = ""; infoFrom = -1; }
        else Open(i);
    }

    // DrawDrawer(): sertarul lateral animat (drawerT merge de la 0 la 1): fundal
    // intunecat, lista problemelor si sectiunea "Despre proiect".
    void DrawDrawer()
    {
        if (drawerT < 0.01f) return;
        float dw = 460, x = -dw + dw * drawerT;

        Fill(new Rect(0, 0, W, H), new Color(0, 0, 0, 0.6f * drawerT));
        if (drawer && GUI.Button(new Rect(dw, 0, W - dw, H), GUIContent.none, GUIStyle.none)) drawer = false;
        Fill(new Rect(x, 0, dw, H), PANEL);

        Lbl(new Rect(x + 24, 18, 150, 50), "Meniu", 40, TXT, FontStyle.Bold);
        // setare tema: Dark <-> Light (se salveaza si ramane si dupa inchiderea aplicatiei)
        if (Btn(new Rect(x + 176, 18, 190, 56), "Tema: " + (light ? "LIGHT" : "DARK"), DARK, 22)) ToggleTheme();
        if (Btn(new Rect(x + dw - 84, 18, 64, 56), "X", DARK, 30)) drawer = false;

        Lbl(new Rect(x + 24, 80, dw - 48, 30), "PROBLEME", 22, GRAY, FontStyle.Bold);
        float y = 112;
        for (int i = 0; i < 9; i++)
        {
            string nr = (i < 7) ? "VIII." + (i + 1) : (i == 7 ? "IX.1" : "Extra");
            string nume = (i < 6) ? tiles[i].titlu + " - " + tiles[i].sub : tiles[i].titlu;
            Color bc = (cur == i) ? tiles[i].c : ROW;
            if (Btn(new Rect(x + 16, y, dw - 32, 42), "", bc, 24)) Go(i);
            Fill(new Rect(x + 30, y + 13, 16, 16), tiles[i].c);
            Lbl(new Rect(x + 58, y, dw - 90, 42), nr + "  " + nume, 24, TXT, FontStyle.Bold, TextAnchor.MiddleLeft);
            y += 46;
        }

        Lbl(new Rect(x + 24, y + 4, dw - 48, 30), "DESPRE PROIECT", 22, GRAY, FontStyle.Bold);
        y += 34;
        string[] extra = { "Echipa Backtrackers", "Aplicatii in viata reala", "Informatii probleme" };
        Color[] ec = { new Color(0.36f, 0.42f, 0.90f), new Color(0.10f, 0.65f, 0.45f), new Color(0.85f, 0.55f, 0.15f) };
        for (int k = 0; k < 3; k++)
        {
            Color bc = (cur == 9 + k) ? ec[k] : ROW;
            if (Btn(new Rect(x + 16, y, dw - 32, 42), "", bc, 24)) Go(9 + k);
            Fill(new Rect(x + 30, y + 13, 16, 16), ec[k]);
            Lbl(new Rect(x + 58, y, dw - 90, 42), extra[k], 24, TXT, FontStyle.Bold, TextAnchor.MiddleLeft);
            y += 46;
        }
    }

    // ---------- pagini informative ----------
    // DrawInfo(): pagina "Echipa" (9), "Aplicatii" (10) sau "Informatii probleme" (11).
    void DrawInfo()
    {
        Fill(new Rect(0, 0, W, H), BG);
        if (cur == 11) { DrawProblemInfo(); return; }
        string t = (cur == 9) ? "Echipa Backtrackers" : "Aplicatii in viata reala";
        Lbl(new Rect(104, 18, W - 124, 60), t, 46, TXT, FontStyle.Bold, TextAnchor.MiddleLeft);
        if (cur == 9) DrawTeam();
        else DrawScroll(new Rect(40, 100, W - 80, H - 130), Aplicatii());
    }

    // DrawTeam(): cele 4 carduri cu membrii echipei (initiala intr-un patrat colorat).
    void DrawTeam()
    {
        string[] nume = { "Razvan", "Mario", "Bogdan", "Raisa" };
        Color[] col = { tiles[0].c, tiles[2].c, tiles[4].c, tiles[6].c };
        float m = 40, gap = 24, top = 120, ch = 300;
        float cw = (W - 2 * m - 3 * gap) / 4f;

        for (int i = 0; i < 4; i++)
        {
            Rect rc = new Rect(m + i * (cw + gap), top, cw, ch);
            GUI.Box(rc, GUIContent.none, Rounded(PANEL));
            Rect av = new Rect(rc.x + cw / 2f - 60, rc.y + 30, 120, 120);
            GUI.Box(av, GUIContent.none, Rounded(col[i]));
            Lbl(av, nume[i].Substring(0, 1), 72, Color.white, FontStyle.Bold, TextAnchor.MiddleCenter);
            Lbl(new Rect(rc.x, rc.y + 170, cw, 50), nume[i], 40, TXT, FontStyle.Bold, TextAnchor.UpperCenter);
            Lbl(new Rect(rc.x, rc.y + 225, cw, 40), "Membru al echipei", 24, GRAY, FontStyle.Normal, TextAnchor.UpperCenter);
        }

        Lbl(new Rect(m, top + ch + 30, W - 2 * m, 160),
            "Proiect la informatica: backtracking in C#, facut in Unity.\nPermutari, aranjamente, combinari, cercuri, saritura calului si Sudoku, intr-o aplicatie pentru telefon.",
            28, GRAY, FontStyle.Normal, TextAnchor.UpperCenter);
    }

    // DrawScroll(): panou generic cu text lung si derulare prin tragere (folosit la
    // paginile de informatii). Aceeasi idee ca la DrawList().
    void DrawScroll(Rect lr, string text)
    {
        GUI.Box(lr, GUIContent.none, Rounded(BOX));
        listStyle.richText = true;
        float contentH = listStyle.CalcHeight(new GUIContent(text), lr.width - 48) + 30;

        Event e = Event.current;
        if (!drawer && e.type == EventType.MouseDown && lr.Contains(e.mousePosition)) dragging = true;
        if (e.type == EventType.MouseUp) dragging = false;
        if (e.type == EventType.MouseDrag && dragging) { scrollY -= e.delta.y; e.Use(); }
        if (e.type == EventType.ScrollWheel && lr.Contains(e.mousePosition)) { scrollY += e.delta.y * 25; e.Use(); }
        scrollY = Mathf.Clamp(scrollY, 0, Mathf.Max(0, contentH - lr.height));

        GUI.BeginGroup(lr);
        GUI.Label(new Rect(24, 10 - scrollY, lr.width - 48, contentH), text, listStyle);
        GUI.EndGroup();
    }

    // ================= INFORMATII DESPRE PROBLEME =================
    // DrawProblemInfo(): pagina de explicatii (enunt, cod, complexitate). Sus are
    // butoane pentru a comuta intre cele 9 probleme; textul vine din InfoText().
    void DrawProblemInfo()
    {
        if (Btn(new Rect(100, 20, 190, 56), "<  Inapoi", DARK, 26))
        {
            if (infoFrom >= 0) Open(infoFrom); else { ClearVisual(); cur = -1; }
            return;
        }
        string sub = (infoIdx < 6) ? " (" + tiles[infoIdx].sub + ")" : "";
        Lbl(new Rect(306, 18, W - 410, 60), "Informatii: " + tiles[infoIdx].titlu + sub, 38, tiles[infoIdx].c, FontStyle.Bold, TextAnchor.MiddleLeft);

        string[] nr = { "VIII.1", "VIII.2", "VIII.3", "VIII.4", "VIII.5", "VIII.6", "VIII.7", "IX.1", "Sudoku" };
        float gap = 8, cw = (W - 80 - 8 * gap) / 9f;
        for (int i = 0; i < 9; i++)
            if (Btn(new Rect(40 + i * (cw + gap), 92, cw, 52), nr[i], infoIdx == i ? tiles[i].c : DARK, 20))
            { infoIdx = i; scrollY = 0; }

        DrawScroll(new Rect(40, 160, W - 80, H - 190), InfoText(infoIdx));
    }

    // Sec() / Cod(): formateaza (rich text) un titlu de sectiune, respectiv o linie de cod.
    string Sec(string t) { return "<color=#" + Hex(ACCENT) + "><b>" + t + "</b></color>\n"; }
    string Cod(string c) { return "<color=#" + Hex(CODE) + ">" + c + "</color>\n"; }

    // InfoText(): alege textul explicativ potrivit problemei i.
    string InfoText(int i)
    {
        switch (i)
        {
            case 0: case 1: return InfoPerm(i == 0);
            case 2: case 3: return InfoArj(i == 2);
            case 4: case 5: return InfoComb(i == 4);
            case 6: return InfoCercuri();
            case 7: return InfoCal();
            default: return InfoSudoku();
        }
    }

    // explicatia comuna pentru varianta recursiva / iterativa (lim = ultima pozitie: n sau P)
    string RecIter(bool rec, string lim)
    {
        if (rec)
            return Sec("Varianta recursiva") +
                "Functia Rec(k) completeaza pozitia k din stiva st[]. Pentru fiecare valoare i de la 1 la n pune st[k] = i si, daca Valid(k), apeleaza Rec(k + 1). Cand k depaseste " + lim + ", stiva contine o solutie completa. Intoarcerea din apel (return) este chiar backtracking-ul.\n" +
                Cod("void Rec(int k) {") +
                Cod("   if (k > " + lim + ") { Afiseaza(); return; }") +
                Cod("   for (int i = 1; i <= n; i++) {") +
                Cod("      st[k] = i;") +
                Cod("      if (Valid(k)) Rec(k + 1);") +
                Cod("   }") +
                Cod("}") + "\n";

        return Sec("Varianta iterativa") +
            "Nu mai folosim recursivitatea: stiva st[] si pozitia k sunt gestionate de noi. Daca mai exista valori pentru pozitia k, incercam urmatoarea (st[k]++). Daca e valida, fie am gasit solutia (k == " + lim + "), fie urcam la k + 1 cu st[k + 1] = 0. Daca nu mai sunt valori, ne intoarcem: k--.\n" +
            Cod("k = 1; st[1] = 0;") +
            Cod("while (k > 0) {") +
            Cod("   if (st[k] < n) {") +
            Cod("      st[k]++;") +
            Cod("      if (Valid(k)) {") +
            Cod("         if (k == " + lim + ") Afiseaza();") +
            Cod("         else { k++; st[k] = 0; }") +
            Cod("      }") +
            Cod("   } else k--;") +
            Cod("}") + "\n" +
            "Rezultatul si ordinea solutiilor sunt aceleasi ca la varianta recursiva. Pentru a vedea pas cu pas cum se muta k, foloseste modul PAS CU PAS din aplicatie.\n\n";
    }

    string InfoPerm(bool rec)
    {
        return
            Sec("Enunt") +
            "Se citeste n. Sa se genereze toate permutarile multimii {1, 2, ..., n}, adica toate modurile de a ordona cele n elemente.\n\n" +
            Sec("Conditia de validitate") +
            "Valorile din stiva trebuie sa fie distincte: st[k] != st[j] pentru orice j < k.\n" +
            Cod("for (j = 1; j < k; j++) if (st[j] == st[k]) return false;") + "\n" +
            RecIter(rec, "n") +
            Sec("Cate solutii sunt") +
            "n! = 1 * 2 * ... * n. De exemplu 3! = 6, 4! = 24, 9! = 362 880.\n\n" +
            Sec("Exemplu n = 3") +
            "1 2 3,  1 3 2,  2 1 3,  2 3 1,  3 1 2,  3 2 1\n\n" +
            Sec("Complexitate") +
            "Timpul creste cu n! (inmultit cu un factor mic, n, pentru verificare si afisare), deci n mare devine repede imposibil. Memoria folosita: O(n), doar stiva.\n";
    }

    string InfoArj(bool rec)
    {
        return
            Sec("Enunt") +
            "Se citesc n si p. Sa se genereze toate aranjamentele de n luate cate p: submultimi ordonate de p elemente din {1, ..., n}, unde ordinea conteaza ((1,2) difera de (2,1)).\n\n" +
            Sec("Conditia de validitate") +
            "Ca la permutari, valorile trebuie sa fie distincte. Singura diferenta este ca ne oprim la pozitia P, nu la n.\n" +
            Cod("for (j = 1; j < k; j++) if (st[j] == st[k]) return false;") + "\n" +
            RecIter(rec, "P") +
            Sec("Cate solutii sunt") +
            "A(n, p) = n! / (n - p)!. De exemplu A(4, 2) = 12 si A(5, 3) = 60. Cand p = n obtii exact permutarile.\n\n" +
            Sec("Exemplu n = 3, p = 2") +
            "1 2,  1 3,  2 1,  2 3,  3 1,  3 2\n\n" +
            Sec("Unde se vede in viata") +
            "Un cod PIN din 4 cifre diferite, un podium cu 3 locuri: conteaza cine e pe ce loc.\n";
    }

    string InfoComb(bool rec)
    {
        return
            Sec("Enunt") +
            "Se citesc n si k. Sa se genereze toate combinarile de n luate cate k: submultimi cu k elemente din {1, ..., n}, unde ordinea NU conteaza ({1,2} este aceeasi multime cu {2,1}). In cod, numarul de elemente este notat P, ca sa nu-l confunzi cu pozitia k din stiva.\n\n" +
            Sec("Conditia de validitate") +
            "Cerem valorile in ordine strict crescatoare, ca sa nu obtinem aceeasi multime in alta ordine: st[k] > st[k - 1], cu st[0] = 0.\n" +
            Cod("return st[k] > st[k - 1];") + "\n" +
            RecIter(rec, "P") +
            Sec("Cate solutii sunt") +
            "C(n, k) = n! / (k! * (n - k)!). De exemplu C(5, 2) = 10, iar la loto (6 din 49) sunt C(49, 6) = 13 983 816 de variante. Legatura cu aranjamentele: A(n, k) = C(n, k) * k!.\n\n" +
            Sec("Exemplu n = 4, k = 2") +
            "1 2,  1 3,  1 4,  2 3,  2 4,  3 4\n\n" +
            Sec("De retinut") +
            "Fata de aranjamente se schimba doar functia Valid, restul programului ramane la fel. Asta arata cat de general este backtracking-ul.\n";
    }

    string InfoCercuri()
    {
        return
            Sec("Enunt (VIII.7)") +
            "Cinci cercuri se intersecteaza in lant si contin literele A, B, C, D, E, F, G, H, I: {A, B}, {B, C, D}, {D, E, F}, {F, G, H}, {H, I}. Sa se scrie in fisierul cercuri.out toate modurile de a inlocui literele cu cifrele 1-9 (fiecare o singura data), astfel incat suma cifrelor din fiecare cerc sa fie aceeasi.\n\n" +
            Sec("Idee") +
            "Generam, prin backtracking, toate permutarile cifrelor 1-9 pe cele 9 litere. La final pastram doar pe cele la care cele 5 sume sunt egale.\n\n" +
            Sec("Conditia finala") +
            Cod("A + B == B + C + D == D + E + F == F + G + H == H + I") + "\n" +
            "Din egalitati rezulta: A = C + D, B + C = E + F, D + E = G + H si F + G = I. Cu aceste relatii poti taia (renunta) devreme combinatiile care nu au sanse.\n\n" +
            Sec("Rezultat") +
            "Cu aceasta configuratie de cercuri sunt 8 solutii. Le rasfoiesti din aplicatie, iar fisierul cercuri.out este salvat in folderul aplicatiei.\n\n" +
            Sec("Complexitate") +
            "Sunt 9! = 362 880 de permutari de verificat. Pentru un calculator e foarte putin, deci nu e nevoie de optimizari.\n\n" +
            Sec("Joaca tu") +
            "In aplicatie, modul JOACA TU iti da cifrele: apesi o litera, apoi o cifra, iar sumele din cercuri se calculeaza live.\n";
    }

    string InfoCal()
    {
        return
            Sec("Enunt (IX.1)") +
            "Un cal de sah porneste de pe o casuta a unei table N x N. Trebuie sa viziteze toate casutele, fiecare exact o data, mutand ca la sah (in forma de L).\n\n" +
            Sec("Cele 8 mutari") +
            Cod("dx = { 2, 1, -1, -2, -2, -1,  1,  2 }") +
            Cod("dy = { 1, 2,  2,  1, -1, -2, -2, -1 }") + "\n" +
            Sec("Backtracking") +
            "Din pozitia curenta incerci pe rand cele 8 mutari. Marchezi casuta cu numarul pasului; daca nu mai ai nicio mutare valida inainte de a fi acoperit toata tabla, stergi ultima mutare si incerci alta.\n\n" +
            Sec("De ce nu merge simplu pe 8x8") +
            "Backtracking-ul simplu poate face milioane de pasi pe o tabla 8x8. De aceea aplicatia foloseste regula lui Warnsdorff: din cele 8 mutari alegi mereu casuta de la care ai cele mai putine mutari ramase. Astfel treci primele prin casutele greu de atins, iar tura se gaseste aproape instant.\n\n" +
            Sec("Observatii") +
            "•  Pe o tabla 4 x 4 nu exista nicio tura, de aceea aplicatia incepe de la 5.\n" +
            "•  Pe table cu latura impara tura trebuie sa porneasca dintr-o casuta de aceeasi culoare cu coltul; din celelalte nu exista, iar aplicatia te anunta.\n" +
            "•  In aplicatie poti apasa direct pe o casuta ca sa alegi startul.\n";
    }

    string InfoSudoku()
    {
        return
            Sec("Regula jocului") +
            "Tabla are 9 x 9 casute. Completeaza-le cu cifre de la 1 la 9, astfel incat fiecare rand, fiecare coloana si fiecare patrat 3 x 3 sa contina toate cifrele o singura data.\n\n" +
            Sec("Backtracking pe Sudoku") +
            "Cauti prima casuta goala si incerci cifrele 1-9. Pentru fiecare, verifici daca e valida pe rand, coloana si patrat. Daca da, mergi mai departe; daca ajungi la o casuta unde nu merge nicio cifra, te intorci la casuta precedenta si schimbi cifra.\n" +
            Cod("bool Rezolva() {") +
            Cod("   (r, c) = prima casuta goala; daca nu exista: return true;") +
            Cod("   for (v = 1; v <= 9; v++)") +
            Cod("      if (Ok(r, c, v)) {") +
            Cod("         b[r, c] = v;") +
            Cod("         if (Rezolva()) return true;") +
            Cod("         b[r, c] = 0;   // revenire") +
            Cod("      }") +
            Cod("   return false;") +
            Cod("}") + "\n" +
            Sec("Ce face aplicatia") +
            "•  Generatorul umple o tabla completa random cu backtracking.\n" +
            "•  Apoi scoate cifre pe rand si numara solutiile (alegand mereu casuta cu cele mai putine variante). Pastreaza o scoatere doar daca puzzle-ul ramane cu o singura solutie.\n" +
            "•  Nivelurile Usor, Mediu si Greu inseamna mai putine cifre date.\n" +
            "•  Butonul REZOLVA (BACKTRACKING) arata algoritmul live, cu numarul de pasi.\n\n" +
            Sec("Complexitate") +
            "In cel mai rau caz sunt 9^(casute goale) variante, dar verificarile taie aproape toata cautarea, deci un Sudoku se rezolva in cateva mii de pasi.\n\n" +
            Sec("Indicii si record") +
            "Indiciul completeaza o casuta corect, dar un joc cu indicii nu mai salveaza record. Cel mai bun timp pe fiecare nivel se pastreaza si dupa inchiderea aplicatiei.\n";
    }

    string Aplicatii()
    {
        string h1 = "<color=#" + Hex(ACCENT) + "><b>", h2 = "</b></color>\n";
        return
            h1 + "Permutari" + h2 +
            "•  Ordinea in care faci mai multe sarcini sau livrari (comis-voiajorul cauta cea mai buna ordine).\n" +
            "•  Testarea programelor: verifici toate ordonarile posibile ale unor pasi.\n\n" +
            h1 + "Aranjamente" + h2 +
            "•  PIN-uri si parole: 1234 difera de 4321, deci ordinea conteaza.\n" +
            "•  Clasamente si podiumuri, locuri numerotate la masa sau in avion.\n\n" +
            h1 + "Combinari" + h2 +
            "•  Loto: alegi 6 numere din 49 si ordinea nu conteaza.\n" +
            "•  Alegerea unei echipe sau a ingredientelor la pizza.\n\n" +
            h1 + "Sudoku si backtracking" + h2 +
            "•  Incerci o cifra; daca ajungi intr-un blocaj, te intorci si alegi alta. Aceeasi idee rezolva orarul scolii si colorarea hartilor.\n\n" +
            h1 + "Cercuri (suma egala)" + h2 +
            "•  Problema cu restrictii, ca la planificarea resurselor sau la patratele magice.\n\n" +
            h1 + "Saritura calului" + h2 +
            "•  Un traseu care trece o singura data prin fiecare loc: roboti de depozit, gaurirea placilor electronice.\n" +
            "•  Regula lui Warnsdorff: alegi mereu varianta cu cele mai putine optiuni ramase.\n";
    }

    // ---------- etichete 3D desenate peste scena ----------
    // DrawTags(): transforma pozitia 3D a fiecarei etichete in coordonate de ecran
    // (WorldToScreenPoint) si scrie textul acolo (numerele de pe tabla, literele cercurilor).
    void DrawTags()
    {
        if (cam == null) return;
        foreach (Tag t in tags)
        {
            Vector3 sp = cam.WorldToScreenPoint(t.pos);
            if (sp.z < 0) continue;
            float gx = sp.x / s, gy = (Screen.height - sp.y) / s;
            Color c = (t.ck == 1) ? TXT : (t.ck == 2) ? GOOD : t.col; c.a = t.sc;
            Lbl(new Rect(gx - 70, gy - 45, 140, 90), t.text, t.size, c, FontStyle.Bold, TextAnchor.MiddleCenter);
        }
    }

    // ================= BACKTRACKING 1-6 =================
    // Compute(): pregateste parametrii (N, P, tipul) si ruleaza backtracking-ul:
    // indexii pari = recursiv (Rec), impari = iterativ (Iter). La final construieste
    // antetul si textul listei de solutii.
    void Compute()
    {
        sb = new StringBuilder();
        count = 0; N = n; st[0] = 0;
        comb = (cur == 4 || cur == 5);
        P = (cur <= 1) ? n : p;

        if (cur % 2 == 0) Rec(1); else Iter();

        resHeader = "Total: " + count + " solutii" + (count > MAX ? "  (primele " + MAX + ")" : "");
        resText = sb.ToString();
    }

    // Valid(k): conditia de validitate pentru pozitia k.
    //  - combinari: st[k] > st[k - 1] (ordine strict crescatoare)
    //  - permutari / aranjamente: nicio valoare nu se repeta in st[1..k]
    bool Valid(int k)
    {
        if (comb) return st[k] > st[k - 1];
        for (int j = 1; j < k; j++) if (st[j] == st[k]) return false;
        return true;
    }

    // Afiseaza(): se apeleaza cand stiva contine o solutie completa; o numara si
    // o adauga la text (doar primele MAX, ca sa nu incarce memoria).
    void Afiseaza()
    {
        count++;
        if (count <= MAX)
        {
            for (int i = 1; i <= P; i++) sb.Append(st[i]).Append("  ");
            sb.Append('\n');
        }
    }

    // Rec(): backtracking RECURSIV. Pe pozitia k incearca toate valorile 1..N;
    // daca sunt valide, continua cu k + 1. Cand k > P, are o solutie. Intoarcerea
    // din apel (return) este chiar "backtracking-ul".
    void Rec(int k)
    {
        if (k > P) { Afiseaza(); return; }
        for (int i = 1; i <= N; i++) { st[k] = i; if (Valid(k)) Rec(k + 1); }
    }

    // Iter(): acelasi backtracking, dar ITERATIV, cu stiva gestionata manual:
    // daca mai sunt valori la k, creste st[k]; daca e valid, avanseaza sau afiseaza;
    // altfel k-- (revenire). Se termina cand k ajunge 0.
    void Iter()
    {
        int k = 1; st[1] = 0;
        while (k > 0)
        {
            if (st[k] < N) { st[k]++; if (Valid(k)) { if (k == P) Afiseaza(); else { k++; st[k] = 0; } } }
            else k--;
        }
    }

    // ================= SUDOKU =================
    // SudOk(): verifica daca cifra v poate sta in celula (r, c): nu apare deja
    // pe acelasi rand, pe aceeasi coloana sau in acelasi patrat 3x3.
    bool SudOk(int[,] b, int r, int c, int v)
    {
        for (int i = 0; i < 9; i++)
        {
            if (i != c && b[r, i] == v) return false;
            if (i != r && b[i, c] == v) return false;
        }
        int br = r / 3 * 3, bc = c / 3 * 3;
        for (int i = br; i < br + 3; i++)
            for (int j = bc; j < bc + 3; j++)
                if ((i != r || j != c) && b[i, j] == v) return false;
        return true;
    }

    // numara solutiile (maxim 'limit'), alegand mereu casuta cu cele mai putine variante
    // SudCount(): backtracking care numara solutiile unui Sudoku (se opreste la limit).
    // Alege mereu celula cu cele mai putine variante, ceea ce taie mult cautarea.
    // Serveste la generator: un puzzle e bun doar daca are exact o solutie.
    int SudCount(int[,] b, int limit)
    {
        int br = -1, bc = -1, bn = 10;
        for (int r = 0; r < 9; r++)
            for (int c = 0; c < 9; c++)
                if (b[r, c] == 0)
                {
                    int nc = 0;
                    for (int v = 1; v <= 9; v++) if (SudOk(b, r, c, v)) nc++;
                    if (nc == 0) return 0;
                    if (nc < bn) { bn = nc; br = r; bc = c; }
                }
        if (br < 0) return 1;
        int total = 0;
        for (int v = 1; v <= 9; v++)
            if (SudOk(b, br, bc, v))
            {
                b[br, bc] = v;
                total += SudCount(b, limit - total);
                b[br, bc] = 0;
                if (total >= limit) break;
            }
        return total;
    }

    // ShuffleInts(): amesteca un vector (Fisher-Yates).
    void ShuffleInts(int[] a)
    {
        for (int i = a.Length - 1; i > 0; i--)
        {
            int j = Random.Range(0, i + 1);
            int t = a[i]; a[i] = a[j]; a[j] = t;
        }
    }

    // FillGrid(): genereaza o tabla Sudoku completa prin backtracking. Pentru fiecare
    // celula incearca cifrele 1-9 in ordine aleatorie, deci tabla difera de fiecare data.
    bool FillGrid(int[,] b, int pos)
    {
        if (pos == 81) return true;
        int r = pos / 9, c = pos % 9;
        int[] d = { 1, 2, 3, 4, 5, 6, 7, 8, 9 };
        ShuffleInts(d);
        foreach (int v in d)
            if (SudOk(b, r, c, v))
            {
                b[r, c] = v;
                if (FillGrid(b, pos + 1)) return true;
                b[r, c] = 0;
            }
        return false;
    }

    // NewSudoku(): creeaza un joc nou: (1) tabla completa cu FillGrid, (2) scoate cifre
    // in ordine aleatorie, pastrand o scoatere doar daca puzzle-ul are inca o singura
    // solutie (SudCount == 1), (3) marcheaza celulele ramase ca "fixe".
    // Numarul de cifre scoase depinde de nivel (36 / 46 / 54).
    void NewSudoku()
    {
        StopAllCoroutines();
        sdInit = true; sdSolving = false; sdWrong = false; sdWon = false; sdMsg = ""; sdTime = 0; sX = -1; sY = -1; sdHints = 0;

        int[,] full = new int[9, 9];
        FillGrid(full, 0);
        sdSol = (int[,])full.Clone();
        sdG = (int[,])full.Clone();

        int target = (sdLevel == 0) ? 36 : (sdLevel == 1) ? 46 : 54;
        int[] idx = new int[81];
        for (int i = 0; i < 81; i++) idx[i] = i;
        ShuffleInts(idx);

        int removed = 0;
        foreach (int id in idx)
        {
            if (removed >= target) break;
            int r = id / 9, c = id % 9;
            int keep = sdG[r, c];
            sdG[r, c] = 0;
            int[,] tmp = (int[,])sdG.Clone();
            if (SudCount(tmp, 2) == 1) removed++; else sdG[r, c] = keep;
        }

        sdFix = new bool[9, 9];
        for (int r = 0; r < 9; r++)
            for (int c = 0; c < 9; c++)
                sdFix[r, c] = sdG[r, c] != 0;
    }

    // SudConflict(): true daca cifra din (r, c) intra in conflict cu alta (apare in rosu).
    bool SudConflict(int r, int c)
    {
        int v = sdG[r, c];
        return v != 0 && !SudOk(sdG, r, c, v);
    }

    // SudSetVal(): scrie o cifra in celula selectata (0 = sterge). Nu modifica celulele
    // fixe. Daca apare conflict, reda sunetul de eroare; apoi verifica daca jocul e castigat.
    void SudSetVal(int v)
    {
        if (sdSolving || sdWon || sX < 0 || sdFix[sY, sX]) return;
        sdG[sY, sX] = v;
        sdWrong = false; sdMsg = "";
        if (v != 0)
        {
            if (SudConflict(sY, sX)) Sfx(errClip);
            SudCheckWin();
        }
    }

    // SudCheckWin(): daca tabla e plina si fara conflicte, jocul e castigat: sunet,
    // vibratie si salvarea recordului (doar daca nu s-au folosit indicii).
    void SudCheckWin()
    {
        for (int r = 0; r < 9; r++)
            for (int c = 0; c < 9; c++)
                if (sdG[r, c] == 0 || SudConflict(r, c)) return;
        sdWon = true;
        sdMsg = "Bravo! Rezolvat in " + Fmt(sdTime) + "!";
        Sfx(winClip);
        if (sdHints == 0)
        {
            float best = BestTime(sdLevel);
            if (best <= 0f || sdTime < best)
            {
                PlayerPrefs.SetFloat("sdbest" + sdLevel, sdTime);
                PlayerPrefs.Save();
                sdMsg += "\nRecord nou!";
            }
        }
        else sdMsg += "\n(cu indicii: fara record)";
        Buzz();
    }

    // SudHint(): completeaza corect o celula (cea selectata daca e gresita, altfel una
    // la intamplare). Un joc cu indicii nu mai poate salva record.
    void SudHint()
    {
        if (sdSolving || sdWon) return;
        List<int> bad = new List<int>();
        for (int r = 0; r < 9; r++)
            for (int c = 0; c < 9; c++)
                if (!sdFix[r, c] && sdG[r, c] != sdSol[r, c]) bad.Add(r * 9 + c);
        if (bad.Count == 0) return;

        int pick = bad[Random.Range(0, bad.Count)];
        if (sX >= 0 && bad.Contains(sY * 9 + sX)) pick = sY * 9 + sX;
        sY = pick / 9; sX = pick % 9;
        sdG[sY, sX] = sdSol[sY, sX];
        sdHints++;
        sdWrong = false; sdMsg = "Indiciu: am completat o casuta.";
        SudCheckWin();
    }

    // SudVerify(): compara cifrele puse cu solutia; marcheaza cu rosu cele gresite
    // si afiseaza cate sunt gresite sau cate mai raman de completat.
    void SudVerify()
    {
        if (sdSolving || sdWon) return;
        int wrong = 0, empty = 0;
        for (int r = 0; r < 9; r++)
            for (int c = 0; c < 9; c++)
            {
                if (sdFix[r, c]) continue;
                if (sdG[r, c] == 0) empty++;
                else if (sdG[r, c] != sdSol[r, c]) wrong++;
            }
        sdWrong = wrong > 0;
        if (wrong > 0) Sfx(errClip);
        sdMsg = wrong > 0 ? wrong + " casute gresite (rosu)." : "Totul e corect! Mai ai " + empty + " casute.";
    }

    // SudSolveAnim(): corutina care rezolva Sudoku vizibil, prin backtracking iterativ
    // pe lista celulelor goale (emp). k = celula curenta: se incearca urmatoarea cifra
    // valida; daca nu exista, celula se goleste si k-- (backtrack). ppf[speed-1] pasi
    // pe cadru controleaza viteza animatiei.
    IEnumerator SudSolveAnim()
    {
        sdSolving = true; sdWrong = false; sdWon = false; sX = -1; sY = -1;
        for (int r = 0; r < 9; r++)
            for (int c = 0; c < 9; c++)
                if (!sdFix[r, c]) sdG[r, c] = 0;

        List<int> emp = new List<int>();
        for (int r = 0; r < 9; r++)
            for (int c = 0; c < 9; c++)
                if (sdG[r, c] == 0) emp.Add(r * 9 + c);

        int k = 0; long steps = 0;
        while (k >= 0 && k < emp.Count)
        {
            int r = emp[k] / 9, c = emp[k] % 9;
            int v = sdG[r, c] + 1;
            bool placed = false;
            for (; v <= 9; v++)
                if (SudOk(sdG, r, c, v)) { sdG[r, c] = v; placed = true; break; }
            steps++;
            if (placed) k++; else { sdG[r, c] = 0; k--; }
            if (steps % ppf[speed - 1] == 0) { sdMsg = "Backtracking: " + steps + " pasi"; yield return null; }
        }
        sdSolving = false; sdWon = true;
        sdMsg = "Rezolvat prin backtracking in " + steps + " pasi!";
        Sfx(winClip);
    }

    // DrawSudokuUI(): deseneaza tabla 9x9 (celula selectata, linii si cifre cu aceeasi
    // valoare evidentiate, conflicte in rosu, linii groase intre patrate 3x3) si
    // tastatura numerica din dreapta.
    void DrawSudokuUI()
    {
        float B = Mathf.Floor(Mathf.Min(H - 40, W - 424 - 24 - 184 - 16) / 9f) * 9f;
        float cs = B / 9f;
        float bx = 424, by = (H - B) / 2f;

        Fill(new Rect(bx - 4, by - 4, B + 8, B + 8), light ? new Color(0.35f, 0.38f, 0.65f) : new Color(0.55f, 0.58f, 0.85f));

        int selV = (sX >= 0) ? sdG[sY, sX] : 0;
        for (int r = 0; r < 9; r++)
        {
            for (int c = 0; c < 9; c++)
            {
                Rect cr = new Rect(bx + c * cs + 1, by + r * cs + 1, cs - 2, cs - 2);
                Color bg = light ? new Color(0.97f, 0.97f, 1f) : new Color(0.13f, 0.14f, 0.25f);
                if (sX >= 0)
                {
                    bool peer = (r == sY || c == sX || (r / 3 == sY / 3 && c / 3 == sX / 3));
                    if (peer) bg = light ? new Color(0.88f, 0.90f, 0.98f) : new Color(0.18f, 0.20f, 0.35f);
                    if (selV != 0 && sdG[r, c] == selV) bg = light ? new Color(0.78f, 0.72f, 0.96f) : new Color(0.32f, 0.26f, 0.52f);
                    if (r == sY && c == sX) bg = light ? new Color(0.62f, 0.52f, 0.92f) : new Color(0.45f, 0.35f, 0.75f);
                }
                if (sdWrong && !sdFix[r, c] && sdG[r, c] != 0 && sdG[r, c] != sdSol[r, c]) bg = light ? new Color(0.98f, 0.72f, 0.72f) : new Color(0.5f, 0.15f, 0.18f);
                Fill(cr, bg);

                int v = sdG[r, c];
                if (v != 0)
                {
                    Color tcol = sdFix[r, c] ? TXT : (light ? new Color(0.10f, 0.35f, 0.80f) : new Color(0.55f, 0.85f, 1f));
                    if (SudConflict(r, c)) tcol = BAD;
                    Lbl(cr, v.ToString(), (int)(cs * 0.6f), tcol, sdFix[r, c] ? FontStyle.Bold : FontStyle.Normal, TextAnchor.MiddleCenter);
                }
                if (GUI.Button(cr, GUIContent.none, GUIStyle.none)) { sX = c; sY = r; Sfx(clickClip); }
            }
        }

        for (int i = 1; i < 3; i++)
        {
            Fill(new Rect(bx + i * 3 * cs - 2, by, 4, B), light ? new Color(0.35f, 0.38f, 0.65f) : new Color(0.75f, 0.78f, 1f));
            Fill(new Rect(bx, by + i * 3 * cs - 2, B, 4), light ? new Color(0.35f, 0.38f, 0.65f) : new Color(0.75f, 0.78f, 1f));
        }

        float nx = bx + B + 24, ny = by + 20;
        for (int d = 1; d <= 9; d++)
        {
            Rect nr = new Rect(nx + ((d - 1) % 3) * 64, ny + ((d - 1) / 3) * 64, 56, 56);
            if (Btn(nr, d.ToString(), DARK, 30)) SudSetVal(d);
        }
        if (Btn(new Rect(nx, ny + 3 * 64, 184, 56), "STERGE", new Color(0.75f, 0.25f, 0.30f), 24)) SudSetVal(0);
    }

    // ================= CERCURI (VIII.7) =================
    // BuildSols(): calculeaza o singura data toate solutiile problemei cu cercuri
    // (apeland Gen) si le scrie in fisierul cercuri.out din persistentDataPath.
    void BuildSols()
    {
        sols = new List<int[]>();
        System.Array.Clear(ca, 0, 10);
        System.Array.Clear(cfolosit, 0, 10);
        Gen(1);
        try
        {
            var f = new StringBuilder();
            foreach (var a in sols)
                f.AppendLine("A=" + a[1] + " B=" + a[2] + " C=" + a[3] + " D=" + a[4] + " E=" + a[5] +
                             " F=" + a[6] + " G=" + a[7] + " H=" + a[8] + " I=" + a[9]);
            File.WriteAllText(Path.Combine(Application.persistentDataPath, "cercuri.out"), f.ToString());
        }
        catch { }
    }

    // Gen(): backtracking recursiv care plaseaza cifrele 1-9 (fara repetari, vectorul
    // cfolosit) pe literele A..I. Cand toate sunt puse (k == 10), verifica daca cele 5
    // sume sunt egale: {A,B}, {B,C,D}, {D,E,F}, {F,G,H}, {H,I}; daca da, salveaza o copie.
    void Gen(int k)
    {
        if (k == 10)
        {
            int sm = ca[1] + ca[2];
            if (ca[2] + ca[3] + ca[4] == sm && ca[4] + ca[5] + ca[6] == sm && ca[6] + ca[7] + ca[8] == sm && ca[8] + ca[9] == sm)
            {
                int[] copie = new int[10]; System.Array.Copy(ca, copie, 10); sols.Add(copie);
            }
            return;
        }
        for (int v = 1; v <= 9; v++)
        {
            if (cfolosit[v]) continue;
            cfolosit[v] = true; ca[k] = v; Gen(k + 1); cfolosit[v] = false;
        }
    }

    // CercuriAnim(): corutina care deseneaza cele 5 cercuri (LineRenderer) si apoi,
    // pe rand, cifrele solutiei curente peste litere, cu efect de aparitie.
    IEnumerator CercuriAnim()
    {
        if (sols.Count == 0) { msg = "Nu exista solutii."; yield break; }
        cam.orthographic = true; cam.transform.rotation = Quaternion.identity; cam.transform.position = new Vector3(6, 0, -10);
        visualRoot = new GameObject("VisualRoot");
        Color[] cc = { new Color(0.55f, 0.36f, 0.96f), new Color(0.93f, 0.28f, 0.60f), new Color(0.98f, 0.60f, 0.10f), new Color(0.06f, 0.72f, 0.51f), new Color(0.02f, 0.71f, 0.83f) };

        for (int i = 0; i < 5; i++)
        {
            GameObject g = new GameObject("Cerc" + i);
            g.transform.SetParent(visualRoot.transform); g.transform.position = new Vector3(i * 3f, 0, 0);
            LineRenderer lr = g.AddComponent<LineRenderer>(); lr.useWorldSpace = false; lr.loop = true; lr.positionCount = 60;
            lr.startWidth = lr.endWidth = 0.12f; lr.material = LineMat(); lr.startColor = lr.endColor = cc[i];
            for (int j = 0; j < 60; j++) { float a = j * 6f * Mathf.Deg2Rad; lr.SetPosition(j, new Vector3(Mathf.Cos(a) * 2f, Mathf.Sin(a) * 2f, 0)); }
            if (!cercPlay) yield return new WaitForSeconds(Anim * 0.4f);
        }
        if (cercPlay) yield break;

        int[] sol = sols[solIdx];
        for (int i = 0; i < 9; i++)
        {
            Tag tg = new Tag(); tg.pos = new Vector3(LX[i], 0, 0);
            tg.text = "<color=#" + Hex(GRAY) + "><size=24>" + LAB[i] + "</size></color>\n" + sol[i + 1]; tg.ck = 2;
            tags.Add(tg);
            float t = 0; while (t < 1) { t += Time.deltaTime * 5; tg.sc = Mathf.Clamp01(t); yield return null; }
            yield return new WaitForSeconds(Anim * 0.4f);
        }
        msg = "Suma in fiecare cerc = " + (sol[1] + sol[2]);
    }

    // modul "Joaca tu": litere apasabile + tastatura + sume live
    // DrawCercPlay(): modul "JOACA TU": cele 9 litere sunt butoane (pSel = litera
    // selectata), se calculeaza live suma fiecarui cerc, se verifica daca sumele sunt
    // egale si cifrele distincte (victorie), apoi se deseneaza tastatura 1-9.
    void DrawCercPlay()
    {
        if (cam == null) return;

        for (int i = 0; i < 9; i++)
        {
            Vector3 sp = cam.WorldToScreenPoint(new Vector3(LX[i], 0, 0));
            float gx = sp.x / s, gy = (Screen.height - sp.y) / s;
            Rect r = new Rect(gx - 34, gy - 34, 68, 68);
            bool sel = (pSel == i + 1);
            if (GUI.Button(r, GUIContent.none, Rounded(sel ? new Color(0.55f, 0.40f, 0.90f) : DARK))) pSel = i + 1;
            Lbl(new Rect(r.x, r.y + 2, r.width, 22), LAB[i], 18, GRAY, FontStyle.Normal, TextAnchor.UpperCenter);
            Lbl(r, pv[i + 1] > 0 ? pv[i + 1].ToString() : "", 36, Color.white, FontStyle.Bold, TextAnchor.MiddleCenter);
        }

        int[][] grp = { new[] { 1, 2 }, new[] { 2, 3, 4 }, new[] { 4, 5, 6 }, new[] { 6, 7, 8 }, new[] { 8, 9 } };
        int[] sums = new int[5];
        bool allSum = true;
        for (int g = 0; g < 5; g++)
        {
            int sm = 0; bool full = true;
            foreach (int k in grp[g]) { if (pv[k] == 0) full = false; sm += pv[k]; }
            sums[g] = full ? sm : -1;
            if (!full) allSum = false;
        }
        bool equal = allSum;
        for (int g = 1; g < 5; g++) if (sums[g] != sums[0]) equal = false;

        bool[] used = new bool[10]; bool distinct = true;
        for (int i = 1; i <= 9; i++) { if (pv[i] == 0 || used[pv[i]]) distinct = false; else used[pv[i]] = true; }

        for (int g = 0; g < 5; g++)
        {
            Vector3 sp = cam.WorldToScreenPoint(new Vector3(g * 3f, 2.5f, 0));
            float gx = sp.x / s, gy = (Screen.height - sp.y) / s;
            Color c = sums[g] < 0 ? GRAY : (equal ? GOOD : TXT);
            Lbl(new Rect(gx - 60, gy - 20, 120, 40), sums[g] < 0 ? "?" : "Suma " + sums[g], 26, c, FontStyle.Bold, TextAnchor.MiddleCenter);
        }

        bool won = equal && distinct;
        if (won && !cercWon) { Buzz(); Sfx(winClip); }
        cercWon = won;
        msg = won ? "Bravo! Toate sumele sunt egale!" : (equal ? "Sumele sunt egale, dar cifrele trebuie sa fie 1-9 diferite." : "");

        for (int d = 1; d <= 9; d++)
            if (Btn(new Rect(440 + (d - 1) * 62, H - 84, 56, 56), d.ToString(), DARK, 28))
            {
                if (pSel >= 1 && pSel <= 9) { pv[pSel] = d; pSel = pSel % 9 + 1; }
            }
        if (Btn(new Rect(440 + 9 * 62, H - 84, 90, 56), "STERGE", new Color(0.75f, 0.25f, 0.30f), 18))
            if (pSel >= 1 && pSel <= 9) pv[pSel] = 0;
    }

    // ================= SARITURA CALULULUI (IX.1) =================
    // GasesteTur(): cauta un tur complet al calului pe o tabla size x size, pornind din
    // (sx, sy). La fiecare pas alege dintre cele 8 mutari pe cea care duce la casuta cu
    // cele mai putine mutari ramase (regula lui Warnsdorff). Pozitia de pornire in
    // lista de mutari e aleatorie, iar daca turul esueaza se reia (maxim 300 incercari).
    // Intoarce lista pozitiilor 3D sau null daca nu exista tur din acel start.
    List<Vector3> GasesteTur(int size, int sx, int sy)
    {
        int[] dx = { 2, 1, -1, -2, -2, -1, 1, 2 }; int[] dy = { 1, 2, 2, 1, -1, -2, -2, -1 };
        for (int attempt = 0; attempt < 300; attempt++)
        {
            int[,] board = new int[size, size]; List<Vector3> path = new List<Vector3>(); int x = sx, y = sy; board[x, y] = 1; path.Add(new Vector3(x, 0.5f, y));
            for (int step = 2; step <= size * size; step++)
            {
                int bx = -1, by = -1, bd = 99; int start = Random.Range(0, 8);
                for (int q = 0; q < 8; q++)
                {
                    int i = (start + q) % 8; int nx = x + dx[i], ny = y + dy[i];
                    if (nx < 0 || ny < 0 || nx >= size || ny >= size || board[nx, ny] != 0) continue;
                    int deg = 0;
                    for (int j = 0; j < 8; j++) { int mx = nx + dx[j], my = ny + dy[j]; if (mx >= 0 && my >= 0 && mx < size && my < size && board[mx, my] == 0) deg++; }
                    if (deg < bd) { bd = deg; bx = nx; by = ny; }
                }
                if (bx < 0) break;
                x = bx; y = by; board[x, y] = step; path.Add(new Vector3(x, 0.5f, y));
            }
            if (path.Count == size * size) return path;
        }
        return null;
    }

    // CalAnim(): corutina care construieste scena 3D (tabla din cuburi, startul in verde),
    // calculeaza turul (Warnsdorff) si apoi muta calul (sfera rosie) cu cate un salt arcuit
    // pe fiecare mutare, lasand un traseu galben si numarul pasului.
    // Calul se misca DOAR cat timp calRun == true (butonul START) si sta pe loc cand
    // calRun == false (butonul STOP). Viteza se citeste la fiecare cadru, deci poate fi
    // schimbata si in timpul turului.
    IEnumerator CalAnim()
    {
        int size = n; visualRoot = new GameObject("VisualRoot"); cam.orthographic = false; float c = (size - 1) / 2f;
        cam.transform.position = new Vector3(c, size * 1.15f, c - size * 0.55f); cam.transform.LookAt(new Vector3(c, 0, c));
        Color cA = light ? new Color(0.62f, 0.66f, 0.86f) : new Color(0.16f, 0.17f, 0.32f);
        Color cB = light ? new Color(0.82f, 0.85f, 0.96f) : new Color(0.36f, 0.40f, 0.65f);
        for (int i = 0; i < size; i++)
            for (int j = 0; j < size; j++)
            {
                GameObject cube = GameObject.CreatePrimitive(PrimitiveType.Cube); cube.transform.SetParent(visualRoot.transform);
                cube.transform.position = new Vector3(i, -0.25f, j); cube.transform.localScale = new Vector3(0.95f, 0.1f, 0.95f);
                Color cc = ((i + j) % 2 == 0) ? cA : cB;
                if (i == startX - 1 && j == startY - 1) cc = new Color(0.15f, 0.68f, 0.38f);
                cube.GetComponent<Renderer>().material.color = cc;
            }
        List<Vector3> path = GasesteTur(size, startX - 1, startY - 1);
        if (path == null) { calRun = false; msg = "Nu exista tur din acest start. Alege alta casuta."; yield break; }
        GameObject cal = GameObject.CreatePrimitive(PrimitiveType.Sphere); cal.transform.SetParent(visualRoot.transform);
        cal.transform.position = path[0]; cal.transform.localScale = new Vector3(0.6f, 0.6f, 0.6f); cal.GetComponent<Renderer>().material.color = new Color(1f, 0.3f, 0.3f);
        LineRenderer trace = visualRoot.AddComponent<LineRenderer>(); trace.useWorldSpace = true; trace.positionCount = 1; trace.SetPosition(0, path[0]);
        trace.startWidth = trace.endWidth = 0.06f; trace.material = LineMat(); trace.startColor = trace.endColor = Color.yellow;

        calTotal = path.Count; calStep = 1; calReady = true;   // de acum START are efect
        AddStepTag(path[0], 1);
        for (int i = 1; i < path.Count; i++)
        {
            Vector3 a = path[i - 1], b = path[i]; float t = 0;
            while (t < 1f)
            {
                if (!calRun) { yield return null; continue; }   // STOP: stam pe loc pana la START
                t += Time.deltaTime / (Anim * 0.5f); float tt = Mathf.Clamp01(t);
                Vector3 pos = Vector3.Lerp(a, b, tt); pos.y += Mathf.Sin(tt * Mathf.PI) * 0.8f; cal.transform.position = pos; yield return null;
            }
            trace.positionCount = i + 1; trace.SetPosition(i, b); AddStepTag(b, i + 1); calStep = i + 1;
        }
        calRun = false; calDone = true;
        msg = "Tur complet! " + path.Count + " casute.\nApasa START ca sa-l vezi din nou.";
    }

    // AddStepTag(): pune pe tabla numarul pasului (eticheta 3D) la pozitia data.
    void AddStepTag(Vector3 p3, int nr)
    {
        Tag tg = new Tag(); tg.pos = new Vector3(p3.x, 0, p3.z); tg.text = nr.ToString(); tg.size = 24; tg.sc = 1f; tg.ck = 1; tags.Add(tg);
    }

    // casute apasabile pe tabla: alegi de unde porneste calul
    // DrawPickers(): pune cate un buton invizibil peste fiecare casuta a tablei 3D
    // (pozitia si marimea lor se calculeaza din proiectia pe ecran). Apasarea unei
    // casute seteaza startul si reporneste animatia.
    void DrawPickers()
    {
        if (cam == null) return;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
            {
                Vector3 a = cam.WorldToScreenPoint(new Vector3(i, 0, j));
                Vector3 bx = cam.WorldToScreenPoint(new Vector3(i + 1, 0, j));
                Vector3 bz = cam.WorldToScreenPoint(new Vector3(i, 0, j + 1));
                float w = Mathf.Abs(bx.x - a.x) / s, h = Mathf.Abs(bz.y - a.y) / s;
                float gx = a.x / s, gy = (Screen.height - a.y) / s;
                if (GUI.Button(new Rect(gx - w / 2f, gy - h / 2f, w, h), GUIContent.none, GUIStyle.none))
                {
                    startX = i + 1; startY = j + 1;
                    Refresh();
                    return;
                }
            }
    }
}
