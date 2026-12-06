# Mathematical methods for economics and computation

A fifteen-week course on the mathematics that economics and computer science share: feasible families and greedy choice, convex sets and linear programs, certificates that a solution is optimal, assignment and matching polytopes, rounding, and fixed points that guarantee equilibria. Every week ends with something a student can check without trusting the person who produced it: a counterexample, a dual price vector, an exact rational certificate, or a fixed point.

Each unit has objectives, the Atlas declarations it uses (by full name, with links to their source files and roadmap pages), an original worked lesson, and at least a warm-up and a transfer problem with complete solutions. The worked instances are hand-checkable mathematics. Where a unit says an instance is kernel-checked, it names the Lean declaration that checks it.

## Who it is for

Upper-division undergraduates or first-year graduate students in economics, operations research or computer science.

**Entry.** Linear algebra (matrix–vector products, transposes, solving small systems), proofs by induction and contradiction, sets and functions, and the definitions of continuity and of closed, bounded and compact subsets of $\mathbb{R}^n$. No game theory, optimization or Lean is assumed. Lean is optional: students who skip it read the statements in the linked pages and do the same exercises on paper.

**Entry check.** Let $A = \begin{pmatrix} 1 & 1 \\ 2 & 1 \end{pmatrix}$ and $y = (1, 1)$. Compute $A^{\mathsf T} y$. Then decide whether the set $\{x \in \mathbb{R}^2 : x \ge 0,\ Ax \le (4, 5)\}$ is bounded. (Answer: $A^{\mathsf T} y = (3, 2)$; the set is bounded, since $x_1, x_2 \ge 0$ and $x_1 + x_2 \le 4$ give $0 \le x_i \le 4$.)

## Schedule

| Week | Unit | Lesson file |
|---|---|---|
| 1 | Feasible families: hereditary independence; the empty set versus the empty family | [Greedy choice and matroids](greedy-and-matroids.md#week-1-feasible-families) |
| 2 | Exchange, bases and the greedy invariant | [Greedy choice and matroids](greedy-and-matroids.md#week-2-exchange-bases-and-the-greedy-invariant) |
| 3 | Weighted optimization: listings, oracles, ties and signs of weights | [Greedy choice and matroids](greedy-and-matroids.md#week-3-weighted-optimization) |
| 4 | The converse (Rado–Edmonds) and capstone I | [Greedy choice and matroids](greedy-and-matroids.md#week-4-the-converse-and-capstone-i) |
| 5 | Convex hulls and simplices | [Convexity and linear programming](linear-programming.md#week-5-convex-hulls-and-simplices) |
| 6 | Feasible polyhedra and attainment | [Convexity and linear programming](linear-programming.md#week-6-feasible-polyhedra-and-attainment) |
| 7 | Primal and dual linear programs | [Convexity and linear programming](linear-programming.md#week-7-primal-and-dual-linear-programs) |
| 8 | Strong duality and complementary slackness | [Convexity and linear programming](linear-programming.md#week-8-strong-duality-and-complementary-slackness) |
| 9 | Exact certificates and resource allocation | [Convexity and linear programming](linear-programming.md#week-9-exact-certificates-and-resource-allocation) |
| 10 | The square assignment polytope | [Assignment, matching and rounding](assignment-matching-rounding.md#week-10-the-square-assignment-polytope) |
| 11 | Where degree constraints fail: the triangle | [Assignment, matching and rounding](assignment-matching-rounding.md#week-11-where-degree-constraints-fail) |
| 12 | Deterministic rounding for set cover | [Assignment, matching and rounding](assignment-matching-rounding.md#week-12-deterministic-rounding) |
| 13 | Continuity, compactness, convexity and Brouwer's theorem | [Fixed points and equilibrium](fixed-points-and-equilibrium.md#week-13-brouwers-theorem) |
| 14 | Correspondences and economic equilibrium | [Fixed points and equilibrium](fixed-points-and-equilibrium.md#week-14-correspondences-and-economic-equilibrium) |
| 15 | Capstone: reproduce the certificates and equilibria | [Capstone](capstone.md) |

A separate, dated note, [Research frontier: strongly polynomial linear programming](research-frontier.md), states an open problem precisely and separates it from what the course proves.

## How to read a unit

- **Objectives** say what a student can do at the end of the week.
- **Prerequisites** name the declarations the lesson uses. Each name is the full Lean name; the link after it opens the source file, and a second link, when there is one, opens the roadmap page.
- **Lesson** works one economic or computational example from start to finish.
- **Warm-up** and **Transfer** are problems with worked solutions. The warm-up repeats the lesson's method on a new instance. The transfer changes one hypothesis and asks what survives.
- **Where it is checked** says which statements are kernel-checked and which are only argued in the text.

## Conventions

- Vectors are compared componentwise: $x \le y$ means $x_i \le y_i$ for every $i$.
- Two linear-programming conventions appear in Atlas, and they use the letters $m$ and $n$ in opposite roles. In `MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram` (week 6) a program with $m$ variables and $n$ constraints has an $n \times m$ matrix. In the duality theorems of `MathlibExt.Analysis.Convex.LPDuality`, `MathlibExt.Analysis.Convex.LPWeakDuality` and the rational checker (weeks 7–9) the matrix is $m \times n$: $m$ constraints and $n$ variables. Each unit states which one it uses.
- The standard simplex is Mathlib's `Convexity.StdSimplex`, a type of weight vectors. The older set-valued names `stdSimplex`, `convex_stdSimplex`, `isCompact_stdSimplex` and `convexHull_basis_eq_stdSimplex` are deprecated at the Mathlib version Atlas uses; week 5 explains the bridge.
- "Kernel-checked" means a Lean declaration states the claim and its proof is accepted by the Lean kernel using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Assessment

- 30% weekly problem sets: the warm-up and transfer problems, graded on the stated certificate (a weight function, a dual vector, a fixed point, a missing hypothesis) and not only on the final number.
- 20% counterexamples: for six of the fourteen theorems, submit an instance that satisfies every hypothesis but one and violates the conclusion. Weeks 3, 8, 12, 13 and 14 each contain one model answer.
- 20% midterm after week 8: run the greedy algorithm on a weighted family and either certify optimality or exhibit a better feasible set; then certify a linear program's optimum with a dual vector.
- 30% capstone (week 15).

## Sources

- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press, 2009, §16.4 (procedure GREEDY; Theorem 16.11, p. 442, for strictly positive weights).
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, <https://web.stanford.edu/~boyd/cvxbook/>, §§2.1.3–2.1.4, 2.2.4, 4.3 and 4.3.1, 5.2–5.2.4, 5.5.2 and Exercise 5.23.
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, <http://www.designofapproxalgs.com/>, §§1.2–1.3 (the linear program (1.2), Lemma 1.5 and Theorem 1.6), Appendix A (Theorems A.1 and A.2 and Corollary A.3, pp. 455–456 of the electronic edition) and, for comparison only, §11.1, (11.7)–(11.10).
- N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, chapter 2 (C. H. Papadimitriou, The complexity of finding Nash equilibria), §§2.1 and 2.2.1.
- G. Birkhoff, Tres observaciones sobre el álgebra lineal, *Universidad Nacional de Tucumán, Revista, Serie A* 5 (1946), 147–151.
- S. Kakutani, A generalization of Brouwer's fixed point theorem, *Duke Mathematical Journal* 8 (1941), 457–459.

These are selected readings for each unit, not a reproduction of any syllabus.
