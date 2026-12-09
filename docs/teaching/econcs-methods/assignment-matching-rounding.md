# Assignment, matching and rounding (weeks 10–12)

Part of [Mathematical methods for economics and computation](README.md).

These three weeks ask when a linear program over a combinatorial structure has an integral optimum, what goes wrong when it does not, and how much is lost by rounding a fractional optimum.

## Week 10: the square assignment polytope

### Objectives

- Write the assignment problem for $n$ agents and $n$ jobs as a linear program over doubly stochastic matrices.
- State Birkhoff's theorem and the description of the extreme points.
- Prove that some permutation does at least as well as any fractional assignment, for arbitrary real valuations, without assuming an optimum.
- Explain why a feasible fractional point, and even an optimal one, need not be integral.
- Say precisely which assignment model this covers and which it does not.

### Prerequisites

- `doublyStochastic` and `mem_doublyStochastic_iff_sum` ([Mathlib source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/DoublyStochasticMatrix.lean)): $X \in$ `doublyStochastic R n` exactly when every entry is nonnegative, every row sums to $1$ and every column sums to $1$.
- `doublyStochastic_eq_convexHull_permMatrix` and `extremePoints_doublyStochastic` ([Mathlib source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Birkhoff.lean)): the doubly stochastic matrices are the convex hull of the permutation matrices, and the permutation matrices are exactly its extreme points.
- In `MathlibExt.Combinatorics.SquareAssignment` ([source](../../../MathlibExt/Combinatorics/SquareAssignment.lean)): `assignmentValue v X` $= \sum_i \sum_j v_{ij} X_{ij}$, `permValue v σ` $= \sum_i v_{i\,\sigma(i)}$ (agent $i$ gets job $\sigma(i)$), `exists_perm_assignmentValue_le`, `exists_permMatrix_isMaxOn`, `exists_permMatrix_isMinOn` and `assignmentValue_le_of_forall_permValue_le`.

### Lesson

*The model.* There are $n$ agents and $n$ jobs; agent $i$ values job $j$ at $v_{ij}$, any real number. An *assignment* gives each agent exactly one job and fills each job exactly once: a permutation $\sigma$, with welfare $\sum_i v_{i\,\sigma(i)}$. This is the complete balanced bipartite graph: every agent may take every job, and the two sides have the same size. A *fractional assignment* $X$ lets agent $i$ hold the share $X_{ij} \ge 0$ of job $j$, with each agent's shares summing to $1$ and each job's shares summing to $1$: a doubly stochastic matrix. Its welfare is $\sum_{i,j} v_{ij} X_{ij}$. One reading is time-sharing; another is a lottery over assignments.

*Integral assignments dominate.* By Birkhoff's theorem, $X = \sum_\sigma \lambda_\sigma P_\sigma$ with $\lambda_\sigma \ge 0$, $\sum_\sigma \lambda_\sigma = 1$, where $P_\sigma$ is the permutation matrix of $\sigma$. Welfare is linear in $X$, so

$$\sum_{i,j} v_{ij} X_{ij} = \sum_\sigma \lambda_\sigma \sum_i v_{i\,\sigma(i)} \le \max_\sigma \sum_i v_{i\,\sigma(i)}.$$

The existing Atlas lemma [`MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic`](../../../MathlibExt/Analysis/Matrix/TraceEigenvalues.lean) uses this decomposition to prove the cost inequality: some permutation costs no more than the fractional assignment. Apply it to the negated valuations for the welfare inequality. A weighted average never exceeds its largest term. This is `exists_perm_assignmentValue_le`: for *every* doubly stochastic $X$ and *every* real valuation matrix, some permutation is at least as good. Nothing is assumed about optimality of $X$, and negative valuations are allowed. Choosing a best permutation over the finite set of permutations then gives `exists_permMatrix_isMaxOn`: the linear program's maximum is attained at a permutation matrix.

*Worked: two agents, two jobs.* Valuations (rows are agents, columns are jobs)

$$v = \begin{pmatrix} 3 & 1 \\ 2 & 4 \end{pmatrix}.$$

The identity assignment (agent $1$ to job $1$, agent $2$ to job $2$) has welfare $3 + 4 = 7$; the swap has $1 + 2 = 3$. The even split $X = \begin{pmatrix} 1/2 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$ is doubly stochastic, with welfare $\tfrac12(3 + 1 + 2 + 4) = 5$. It is the mixture $X = \tfrac12 I + \tfrac12 S$ of the identity and the swap matrix $S$, and indeed $5 = \tfrac12 \cdot 7 + \tfrac12 \cdot 3 \le 7$. The welfare maximum over the polytope is $7$, at the identity; the cost minimum (reading $v$ as costs) is $3$, at the swap. The point $X$ is feasible but not a permutation matrix, and it is not extreme: it is the midpoint of $I$ and $S$.

*Feasibility is needed.* The all-ones matrix gives each agent all of each job. Its "welfare" is $3 + 1 + 2 + 4 = 10 > 7$, more than every permutation; it is not doubly stochastic (each row sums to $2$), and the theorem does not apply.

*Scope.* This is the square, complete case only. Williamson–Shmoys §11.1, constraints (11.7)–(11.10), treat a different program: a bipartite graph $B = (V, W, F)$ in which only the edges $F$ are allowed, every $v \in V$ is matched exactly once and every $w \in W$ at most once, with $V$ and $W$ of possibly different sizes. Their Theorem 11.1 (from their Exercise 4.6) says the extreme points of that region are integral and that a fractional solution can be converted in polynomial time into an integral one of no greater cost. Neither the rectangular integrality theorem nor any algorithm or running time is stated or proved here, and the square theorems above should not be cited for them.

### Warm-up

With $v = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, find all optimal fractional assignments.

**Solution.** Every doubly stochastic $2 \times 2$ matrix has entries summing to $2$, so its welfare is $2$; both permutations also give $2$. Every feasible point is optimal, including the even split, which is not integral. The theorem promises that *some* optimum is a permutation, not that every optimum is.

### Transfer

Three agents and three jobs with $v = \begin{pmatrix} 4 & 1 & 0 \\ 2 & 3 & 1 \\ 0 & 2 & 5 \end{pmatrix}$. Compute the welfare of the uniform matrix $X$ with every entry $\tfrac13$, write $X$ as a convex combination of permutation matrices, and find the best assignment.

**Solution.** The entries of $v$ sum to $5 + 6 + 7 = 18$, so $X$ has welfare $18 / 3 = 6$. The six permutations, written as the jobs of agents $1, 2, 3$:

| Jobs | Welfare |
|---|---|
| $(1, 2, 3)$ | $4 + 3 + 5 = 12$ |
| $(1, 3, 2)$ | $4 + 1 + 2 = 7$ |
| $(2, 1, 3)$ | $1 + 2 + 5 = 8$ |
| $(2, 3, 1)$ | $1 + 1 + 0 = 2$ |
| $(3, 1, 2)$ | $0 + 2 + 2 = 4$ |
| $(3, 2, 1)$ | $0 + 3 + 0 = 3$ |

Each entry $(i, j)$ is used by exactly two of the six permutations, so $X = \tfrac16 \sum_\sigma P_\sigma$, and its welfare is the average $(12 + 7 + 8 + 2 + 4 + 3)/6 = 36/6 = 6$, as computed directly. The best assignment is the identity, with welfare $12 \ge 6$.

### Where it is checked

[MathlibExtTest/Combinatorics/SquareAssignment.lean](../../../MathlibExtTest/Combinatorics/SquareAssignment.lean) (namespace `MathlibExtTest.Combinatorics.SquareAssignment`): `X_mem`, `value_X` ($5$), `value_id` ($7$), `value_swap` ($3$), `X_eq_mixture`, `X_not_permMatrix`, `isGreatest_welfare`, `isLeast_cost`, `feasibility_needed`, and an example with the negated valuations. The warm-up and the $3 \times 3$ transfer are argued in the text.

## Week 11: where degree constraints fail

### Objectives

- Write the degree-constrained fractional matching program of a graph with an explicit incidence table.
- Certify its optimum on the triangle exactly and compare it with the best matching.
- State the odd-set inequality, check that it cuts off the fractional optimum, and relate it to Edmonds' matching polytope theorem.

### Prerequisites

- `MathlibExt.Combinatorics.MatchingPolytopeWanted.matchingPolytope` and `MathlibExt.Combinatorics.MatchingPolytopeWanted.matchingPolytope_eq` ([source](../../../MathlibExt/Combinatorics/MatchingPolytope.lean), [page](../../../blueprint/roadmap/GraphTheory/matchings-and-flows/matching-polytope/matching-polytope-eq.md)): Edmonds' theorem. The convex hull of the incidence vectors of the matchings of a finite graph is the set of $x \ge 0$ with $x(\delta(v)) \le 1$ at every vertex and $x(E[U]) \le \lfloor |U|/2 \rfloor$ for every vertex set $U$ of odd size. (The namespace name is historical; the theorem is proved in that file.)
- `MathlibExt.Combinatorics.MatchingPolytopeWanted.edgeIncidence` ([page](../../../blueprint/roadmap/GraphTheory/matchings-and-flows/matching-polytope/edge-incidence.md)).
- Week 9's checker, `MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap`.

### Lesson

Three students $0, 1, 2$ are pairwise willing to share a room; a room holds two. A *matching* is a set of disjoint pairs. The graph is the triangle with edges

$$e_0 = \{0, 1\}, \quad e_1 = \{1, 2\}, \quad e_2 = \{0, 2\}.$$

*Explicit incidence.* Vertex $0$ lies on $e_0, e_2$; vertex $1$ on $e_0, e_1$; vertex $2$ on $e_1, e_2$. The degree-constrained program is

$$\max\ x_0 + x_1 + x_2 \quad\text{subject to}\quad x_0 + x_2 \le 1,\quad x_0 + x_1 \le 1,\quad x_1 + x_2 \le 1,\quad x \ge 0.$$

*Fractional optimum.* $x = (\tfrac12, \tfrac12, \tfrac12)$ satisfies all three constraints with equality and has value $\tfrac32$. *Upper bound:* adding the three constraints counts each edge twice, $2(x_0 + x_1 + x_2) \le 3$, so every feasible $x$ has value at most $\tfrac32$. The optimum is exactly $\tfrac32$. Week 9's transfer certifies the same number with the dual vector $(\tfrac12, \tfrac12, \tfrac12)$, which the checker accepts at $\varepsilon = 0$.

*Integral optimum.* Any two edges of the triangle share a vertex ($e_0, e_1$ share $1$; $e_1, e_2$ share $2$; $e_0, e_2$ share $0$), so a matching has at most one edge and value at most $1$; a single edge attains $1$. One student always stays alone. The gap between $\tfrac32$ and $1$ shows that the degree constraints alone do not describe the convex hull of matchings.

*The odd-set cut.* Take $U = \{0, 1, 2\}$, of odd size $3$. All three edges have both ends in $U$, so the odd-set inequality reads $x_0 + x_1 + x_2 \le \lfloor 3/2 \rfloor = 1$. The fractional optimum violates it ($\tfrac32 > 1$), and adding it lowers the program's value to $1$, the integral optimum. Edmonds' theorem says that adding all odd-set inequalities yields exactly the convex hull of matchings, for every finite graph; the triangle is the smallest case where they are needed.

*Contrast with week 10.* In the square assignment problem the degree constraints alone (rows and columns summing to $1$) already describe the convex hull of the integral solutions. The triangle is an odd cycle and not bipartite. Nothing here claims that the matching polytope of a general graph has fractional vertices once the odd-set inequalities are added; Edmonds' theorem says it does not.

### Warm-up

Check by direct substitution that $(\tfrac12, \tfrac12, \tfrac12)$ satisfies each degree constraint with equality, and that $(1, 0, 0)$ is feasible and is the incidence vector of a matching.

**Solution.** Each constraint adds two of the three coordinates: $\tfrac12 + \tfrac12 = 1$. For $(1, 0, 0)$: $1 + 0 \le 1$, $1 + 0 \le 1$, $0 + 0 \le 1$; it is the incidence vector of the single edge $\{e_0\}$, a matching.

### Transfer

Repeat the analysis for the five-cycle $C_5$ and for the four-cycle $C_4$.

**Solution.** *$C_5$:* every vertex lies on two edges. The all-halves vector is feasible with value $\tfrac52$, and adding the five degree constraints gives $2 \sum_e x_e \le 5$, so the fractional optimum is $\tfrac52$. A matching in $C_5$ has at most $\lfloor 5/2 \rfloor = 2$ edges, and two non-adjacent edges attain it. The odd-set inequality for all five vertices, $\sum_e x_e \le 2$, cuts off the all-halves point. *$C_4$:* the all-halves vector has value $2$, the degree constraints give $2 \sum_e x_e \le 4$, and two opposite edges form a perfect matching of value $2$: no gap. $C_4$ is bipartite.

### Where it is checked

[MathlibExtTest/Combinatorics/MatchingPolytope.lean](../../../MathlibExtTest/Combinatorics/MatchingPolytope.lean) (namespace `MathlibExtTest.Combinatorics.MatchingPolytope`) proves, for the complete graph on `Fin 3` with the incidence of `matchingPolytope_eq`: `isGreatest_degreePolytope` (the degree program's optimum is exactly $\tfrac32$), `isGreatest_matching` (the best matching has value exactly $1$), `sum_edgeIncidence_le_one` and `degreePolytope_gap`. In the same module, `half_degree_eq` proves equality in every degree constraint, and `half_not_mem_matchingPolytope` shows why the odd-set cut is needed. The cycles of the transfer are argued in the text.

## Week 12: deterministic rounding

### Objectives

- Write the linear-programming relaxation of weighted set cover and define the frequency $f$.
- Prove that thresholding an optimal fractional cover at $1/f$ gives a cover of cost at most $f$ times every integral cover.
- Explain why $f$ is the maximum element frequency and not the largest set size, why $f$ must be positive, and why the test must be inclusive.
- Separate the cost of solving the relaxation from the cost of the rounding step.

### Prerequisites

- `Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover.Problem` with `family`, `weight`, `Covers`, `cost`, `frequency` and `FractionalCover` ([source](../../../CSLibExt/Algorithms/Lean/Approximation/PrimalDualSetCover.lean); pages [frequency](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/lp-based-approximation/frequency.md) and [fractional cover](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/lp-based-approximation/fractional-cover.md)). `p.frequency` is the largest number of sets containing one element; `p.FractionalCover x` says $x \ge 0$ and $\sum_{j : i \in S_j} x_j \ge 1$ for every element $i$.
- `MathlibExt.Combinatorics.Optimization.SetCoverRounding.exists_isMinOn_fractionalCover` ([source](../../../MathlibExt/Combinatorics/Optimization/SetCoverRounding.lean)): if every element lies in some set and $w \ge 0$, an optimal fractional cover exists.
- `Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover.thresholdSet`, `.thresholdSet_isVertexCover`, `.thresholdSet_le_any_cover` and `.singleEdge_tight` ([source](../../../CSLibExt/Algorithms/Lean/Approximation/HypergraphThresholdVertexCover.lean)): `thresholdSet x k` keeps the vertices with $1/k \le x_v$; it covers every edge of size at most $k$; and for an optimal fractional cover with values in $[0, 1]$ it weighs at most $k$ times every integral cover.
- In `Cslib.Algorithms.Lean.Approximation.SetCoverDeterministicRounding` ([source](../../../CSLibExt/Algorithms/Lean/Approximation/SetCoverDeterministicRounding.lean)): `covers_thresholdSet` (Lemma 1.5), `cost_thresholdSet_le` and `cost_thresholdSet_le_optimum` (Theorem 1.6), `exists_lpRounding` (both, starting from the existence of an optimal fractional cover), `roundingStep`, `roundingStep_time` and `roundingStep_ret`.

### Lesson

*The problem.* An advertiser must reach every audience segment $i \in E$. Channel $j \in J$ costs $w_j \ge 0$ and reaches the segments $S_j$. A *cover* is a set $I$ of channels whose segments include all of $E$. The relaxation (Williamson–Shmoys (1.2)) is

$$\min \sum_j w_j x_j \quad\text{subject to}\quad \sum_{j : i \in S_j} x_j \ge 1 \text{ for every } i,\qquad x \ge 0.$$

The *frequency* of $i$ is $f_i = |\{j : i \in S_j\}|$, the number of channels reaching it, and $f = \max_i f_i$.

*Lemma 1.5: the threshold set covers.* Let $x^*$ be feasible and $I = \{j : x^*_j \ge 1/f\}$. Segment $i$'s constraint sums $f_i \le f$ terms to at least $1$, so some term is at least $1/f_i \ge 1/f$; that channel is in $I$ and reaches $i$. Only feasibility and $f_i \le f$ are used, so any upper bound on the frequencies works as the threshold (`covers_thresholdSet` takes `p.frequency ≤ f`).

*Theorem 1.6: the threshold set is cheap.* For $j \in I$, $1 \le f x^*_j$, so

$$w(I) = \sum_{j \in I} w_j \le \sum_{j \in I} w_j\, f x^*_j \le f \sum_j w_j x^*_j \le f \cdot w(C)$$

for every cover $C$: the second step uses $w, x^* \ge 0$, and the last uses optimality of $x^*$ against the incidence vector of $C$, which is feasible. This is `cost_thresholdSet_le`; `cost_thresholdSet_le_optimum` compares with the optimum, and `exists_lpRounding` packages everything from the existence of an optimal $x^*$.

*The bridge to the hypergraph module.* The proofs view the indices $j$ as vertices and each segment $i$ as the edge $\{j : i \in S_j\}$, of size $f_i \le f$; a cover of segments is then a vertex cover of these edges. The hypergraph lemmas require $x \le 1$, which the set-cover relaxation does not. Replacing $x^*$ by $\min(x^*, 1)$ keeps it feasible and optimal and does not change the threshold set, since $1/f \le 1$.

*Frequency, not set size.* Suppose one segment is reached by $k \ge 1$ channels of cost $1$. The frequency is $f = k$, but each channel reaches just one segment. Any fractional cover must spend at least $1$. The uniform cover $x_j = 1/k$ spends exactly $1$, as does the best integral cover (buy one channel). The frequency threshold $1/f = 1/k$ keeps all $k$ channels, so its cost is exactly $f$ times the integral optimum. The largest-set-size threshold is $1$. For $k \ge 2$ it keeps nothing, since every $x_j < 1$; for $k = 1$ the two thresholds coincide and both keep the sole channel.

*Positive frequency.* With no segments, $f = 0$ and, in Lean, $1/0 = 0$: the threshold keeps every channel, while the empty set of channels is already a cover. A channel of cost $1$ then violates $w(I) \le 0 \cdot w(\emptyset)$. Theorem 1.6 needs $f > 0$, which holds as soon as there is a segment and the cover constraints are satisfiable.

*Worked: vertex cover of the triangle, frequency two.* Vertex cover is set cover in which the segments are the edges and channel $j$ is vertex $j$, reaching the edges at $j$: $S_0 = \{e_0, e_2\}$, $S_1 = \{e_0, e_1\}$, $S_2 = \{e_1, e_2\}$, with the edges of week 11. Each edge has two endpoints, so $f = 2$. With unit costs the relaxation is $\min x_0 + x_1 + x_2$ subject to $x_0 + x_1 \ge 1$, $x_1 + x_2 \ge 1$, $x_0 + x_2 \ge 1$. Adding the constraints gives $2 \sum_j x_j \ge 3$, and $x = (\tfrac12, \tfrac12, \tfrac12)$ attains $\tfrac32$, so it is optimal. The inclusive threshold $x_j \ge \tfrac12$ keeps all three vertices, a cover of cost $3$. The best cover, for example $\{0, 1\}$, costs $2$, and indeed $3 \le f \cdot 2 = 4$ (also $3 \le f \cdot \tfrac32$). The strict threshold $x_j > \tfrac12$ keeps no vertex and covers no edge: at a tie, the inclusive test is what Lemma 1.5 proves correct.

*What the cost statement covers.* The instance is given as an explicit list of incidences $(i, j)$ with $i \in S_j$, each listed once ($N = \sum_j |S_j|$ entries), and $x^*$ is given exactly as rationals. `roundingStep` counts each element's incidences ($N$ ticks), takes the maximum of the $n = |E|$ counts ($n$ ticks), and makes one exact rational comparison $1 \le f x^*_j$ for each of the $m = |J|$ channels ($m$ ticks): `roundingStep_time` gives $N + n + m$, and `roundingStep_ret` identifies the output with the threshold set. The ticks are the cost model of `Cslib.Algorithms.Lean.TimeM`; rational arithmetic and list traversal are not charged further. The exact rational input is available in principle for rational weights: write the covering LP as maximization of the negated cost with negated incidence rows. Every element is covered by some set, so the all-ones vector is feasible, and nonnegative costs give objective upper bound zero. [Week 9's certificate existence theorem](linear-programming.md#week-9-exact-certificates-and-resource-allocation) then supplies a rational optimum. This is an existence proof, not a method for finding that optimum. The linear program itself is solved separately and its cost is not counted. That linear programs with rational data can be solved in time polynomial in their binary encoding size (ellipsoid and interior-point methods) is a separate theorem, recorded as a planned page, [Linear programs are solvable in polynomial time](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md). Nothing in this course checks an end-to-end polynomial bound for LP rounding.

### Warm-up

Triangle vertex cover with costs $w_0 = 1$, $w_1 = 1$, $w_2 = 3$. Find the optimal fractional cover and the rounded cover.

**Solution.** The cover $\{0, 1\}$ reaches $e_0$ (both ends), $e_1$ (through $1$) and $e_2$ (through $0$), at cost $2$. For any feasible $x$, the constraints $x_1 + x_2 \ge 1$ and $x_0 + x_2 \ge 1$ give $x_0 + x_1 \ge 2 - 2x_2$, so the cost is $x_0 + x_1 + 3x_2 \ge 2 + x_2 \ge 2$, with equality only when $x_2 = 0$ and then $x_0 = x_1 = 1$. The unique optimum is $(1, 1, 0)$, value $2$. Thresholding at $\tfrac12$ keeps $\{0, 1\}$, cost $2$: here the relaxation is integral and rounding loses nothing.

### Transfer

In the unit-cost triangle, a student uses the threshold $1/3$ instead of $1/2$, reasoning that "no element lies in more than three sets". Is the result a cover, and what guarantee holds? What changes if the student uses $1/1$?

**Solution.** Three is an upper bound on every frequency, so Lemma 1.5 applies with $f' = 3$: the threshold set $\{j : x^*_j \ge \tfrac13\}$ keeps all three vertices and covers. The cost argument gives $w(I) \le f' \cdot \mathrm{OPT} = 6$, a weaker guarantee than with the true $f = 2$, which here gives the same set. With $1/1$, no coordinate of $(\tfrac12, \tfrac12, \tfrac12)$ reaches $1$, the threshold set is empty, and nothing is covered: $1$ is not an upper bound on the frequencies, so Lemma 1.5 does not apply.

### Where it is checked

[CSLibExtTest/Algorithms/Lean/Approximation/SetCoverDeterministicRoundingTests.lean](../../../CSLibExtTest/Algorithms/Lean/Approximation/SetCoverDeterministicRoundingTests.lean) (namespace `Cslib.Algorithms.Lean.Approximation.SetCoverDeterministicRoundingTests`): `triangle_frequency` ($f = 2$), `triangle_halves_optimal`, `triangle_threshold` (inclusive threshold covers with cost $3 \le 2 \cdot 2$; strict threshold covers nothing), `pair_tight` (one element in two sets: the factor $f$ is attained, and thresholding at one over the largest set size keeps nothing), `emptyGround_boundary` (the frequency must be positive), and the incidence list `triangleIncidences` for `roundingStep`. The original hypergraph tightness example is `singleEdge_tight`. The warm-up and transfer are argued in the text.
