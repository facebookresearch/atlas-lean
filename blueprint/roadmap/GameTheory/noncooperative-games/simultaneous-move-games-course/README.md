# Simultaneous-move games: a semester course

This is a fourteen-week undergraduate course on finite games in strategic form, with a bridge to algorithms. One question runs through it: how do payoffs, independently mixed actions and correlated recommendations change what we predict players will do?

Each unit states its learning objectives and its prerequisites, teaches the material with complete arguments, and ends with graduated exercises (A: warm-up, B: core, C: boundary cases and proofs) whose solutions are checked step by step, arithmetic included. The worked examples are tests of the general theorems, never substitutes for them. Each unit closes with pointers to the statement pages of this roadmap that hold the corresponding results.

## Conventions used throughout

- A game has finitely many players and each player has a finite, nonempty set of pure actions. Payoffs are real von Neumann–Morgenstern utilities, and every player maximizes utility. A cost is minus a utility; a player's cost is the other player's utility only in a zero-sum game.
- A pure profile picks one action for each player (a dependent function from players to their action sets). A mixed strategy is a probability vector on a player's own actions; in a mixed profile the players randomize independently.
- A belief of a player is a probability distribution on the opponents' joint profiles, and it may be correlated. A recommendation law (a distribution on profiles) need be neither independent nor obedient; obedience is what makes it a correlated equilibrium.
- In a two-player zero-sum game the row player always maximizes the matrix entry and the column player minimizes it.
- A weak dominator is no worse against every admissible opponent profile and strictly better against at least one. We always say whether a dominator is a pure action or a mixture, and whether it ranges over all actions or only over the surviving actions of a restricted game.
- A maximal improvement path is one that cannot be extended by another strictly improving unilateral move.
- Learning dynamics in repeated play are used through the theorems linked in the relevant units, not reproved here.

## Units in reading order

- [Week 1: Payoff tables and best replies](payoff-tables-and-best-replies.md)
- [Week 2: Strict and weak dominance, by pure actions and by mixtures](strict-and-weak-dominance.md)
- [Week 3: Iterated deletion of dominated actions](iterated-deletion.md)
- [Week 4: Rationalizability](rationalizability.md)
- [Week 5: Independent mixtures and expected payoffs](independent-mixtures-and-expected-payoffs.md)
- [Week 6: Verifying a mixed equilibrium by its supports](verifying-mixed-equilibria-by-supports.md)
- [Week 7: Existence of mixed equilibria, and what it does not give](existence-of-mixed-equilibria.md)
- [Week 8: Correlation and obedience](correlation-and-obedience.md)
- [Week 9: Two-player zero-sum games and the minimax theorem](two-player-zero-sum-games.md)
- [Week 10: Primal and dual certificates for the value](primal-and-dual-certificates.md)
- [Week 11: Support enumeration for bimatrix games](support-enumeration-for-bimatrix-games.md)
- [Week 12: Classifying potential games](classifying-potential-games.md)
- [Week 13: Improvement paths and congestion games](improvement-paths-and-congestion.md)
- [Week 14: Capstone: a certified zero-sum solution](capstone-a-certified-zero-sum-solution.md)
- [Frontier: exact equilibria of rational bimatrix games](frontier-exact-equilibria-of-rational-bimatrix-games.md)

## Prerequisite map

| Week | Topic | Uses weeks |
| --- | --- | --- |
| 1 | Payoff tables and best replies | — |
| 2 | Strict and weak dominance | 1; the theorem on mixed equilibria and exercise B3 also use 5, 6 |
| 3 | Iterated deletion | 2; one theorem is completed in week 9 |
| 4 | Rationalizability | 3; its key lemma is proved in week 9; exercise B3 uses 5 and 6 |
| 5 | Independent mixtures and expected payoffs | 1 |
| 6 | Verifying mixed equilibria by supports | 5 |
| 7 | Existence of mixed equilibria | 6 |
| 8 | Correlation and obedience | 5, 6 |
| 9 | Zero-sum games and the minimax theorem | 6, 7; completes 3 and 4 |
| 10 | Primal and dual certificates | 9 |
| 11 | Support enumeration | 6, 7, 10 |
| 12 | Classifying potential games | 1; one equivalence is completed in week 13 |
| 13 | Improvement paths and congestion games | 12 |
| 14 | Capstone and frontier | 5, 6, 7, 9, 10, 11 |

Lecture order and proof order differ in these places, all forward references with no circularity:

- Week 4 uses a lemma whose proof needs the minimax theorem; the lemma is stated and used in week 4 and proved in week 9, and the schedule-independence theorem of week 3 is completed at the same time. Nothing proved in weeks 5–9 depends on weeks 3–4.
- Week 2's theorem that strictly dominated actions get zero weight in mixed equilibria, week 2's exercise B3 and week 4's exercise B3 use mixed profiles and the support condition of weeks 5 and 6, which do not depend on weeks 2–4.
- Week 12 states that strict acyclicity characterizes generalized ordinal potentials and completes the proof in week 13, which does not depend on that statement.

## Sources

Curricular framing (scope, sequence and examples; not proof references):

- Ben Polak, *ECON 159: Game Theory*, Open Yale Courses, Yale University (Fall 2007), "Course Aims and Methods" and "Outline and Reading". <https://oyc.yale.edu/economics/econ-159>
- Muhamet Yildiz, *14.12 Economic Applications of Game Theory*, MIT OpenCourseWare (Fall 2012), Syllabus: "Course Description" and "Recitations". <https://ocw.mit.edu/courses/14-12-economic-applications-of-game-theory-fall-2012/pages/syllabus/>

Mathematical sources (each unit gives the exact sections, definitions and theorems it follows):

- Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §§2.1–2.5, 3.1–3.3, 4.1–4.3. Chapter index: <https://www.economics.utoronto.ca/osborne/cgt/TOC.HTM>
- John Nash, "Non-Cooperative Games", *Annals of Mathematics* 54 (1951), 286–295, pp. 286–288.
- Rahul Savani and Bernhard von Stengel, "Hard-to-Solve Bimatrix Games", *Econometrica* 74 (2006), 397–429, §§1–2, Lemma 1.
- Sergiu Hart and Andreu Mas-Colell, "A Simple Adaptive Procedure Leading to Correlated Equilibrium", *Econometrica* 68 (2000), 1127–1150, §2.
- Bernhard von Stengel, "Zero-Sum Games and Linear Programming Duality", arXiv:2205.11196v6, §2, Theorems 1–2 and displays (4)–(9). <https://arxiv.org/html/2205.11196v6>
- Tim Roughgarden, *CS261 Lecture #10: The Minimax Theorem and Algorithms for Linear Programming*, Stanford University (2016), §1.4 and §2. <http://timroughgarden.org/w16/l/l10.pdf>
- Dov Monderer and Lloyd S. Shapley, "Potential Games", *Games and Economic Behavior* 14 (1996), 124–143. <https://people.csail.mit.edu/jrennie/trg/papers/monderer-potential-96.pdf>
- Mark Voorneveld and Henk Norde, "A Characterization of Ordinal Potential Games", *Games and Economic Behavior* 19 (1997), 235–242 (<https://ideas.repec.org/a/eee/gamebe/v19y1997i2p235-242.html>); numbered as in Tilburg University FEW Research Memorandum 734 (1996), §4, Theorem 4.1 (<https://pure.uvt.nl/ws/portalfiles/portal/525612/734.pdf>).
- Robert W. Rosenthal, "A Class of Games Possessing Pure-Strategy Nash Equilibria", *International Journal of Game Theory* 2 (1973), 65–67, p. 66, display (\*).
- Xi Chen, Xiaotie Deng and Shang-Hua Teng, "Settling the Complexity of Computing Two-Player Nash Equilibria", arXiv:0704.1678, Theorem 1.1. <https://arxiv.org/abs/0704.1678>

## Other resources and how they differ

- The Yale and MIT courses fix the undergraduate scope and supply examples; their lecture notes are not cited as proofs.
- The public Lean library EconCSLib (<https://github.com/gametheoryinlean/EconCSLib>) uses different definitions from this course in three places, so its results are not drop-in replacements here. Its Nash equilibrium assumes inhabited player and action types. Its iterated elimination of strictly dominated strategies uses pure dominators only, so it stalls on the week 3 example that needs a mixture. Its weak domination is pointwise "no worse" without "strictly better somewhere", so an exact duplicate of an action stands in that relation to it, while here a weak dominator must be strictly better against at least one opponent profile.
- This course works with finite sums over finite action sets throughout; no measure theory on continuous type spaces is needed for finite mixtures.
