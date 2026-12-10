# Convexity and linear programming (weeks 5–9)

Part of [Mathematical methods for economics and computation](README.md).

The running example of weeks 7–9 is a workshop that makes chairs ($s$ of them) and tables ($t$), earning profit $3$ per chair and $2$ per table. It has $4$ hours of labor and $5$ units of wood; a chair uses $1$ hour and $2$ units of wood, a table $1$ hour and $1$ unit:

$$\text{(P)}\quad \max\ 3s + 2t \quad\text{subject to}\quad s + t \le 4,\quad 2s + t \le 5,\quad s, t \ge 0.$$

In matrix form $A = \begin{pmatrix} 1 & 1 \\ 2 & 1 \end{pmatrix}$, $b = (4, 5)$, $c = (3, 2)$.

## Week 5: convex hulls and simplices

### Objectives

- Write a point as a convex combination and decide whether it lies in a convex hull.
- Identify the convex hull of two points with the segment between them, and the standard simplex with the convex hull of the basis vectors.
- Distinguish the *set of vertices* (finitely many points) from its *hull* (a solid figure), and recognize a non-vertex mixture.
- Use the current Mathlib simplex type `Convexity.StdSimplex` and explain why the older set-valued names are not used.

### Prerequisites

- `convexHull` and `convexHull_pair` ([Mathlib source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Hull.lean)): `convexHull 𝕜 {x, y} = segment 𝕜 x y`.
- `Convexity.StdSimplex` and `Convexity.StdSimplex.range_toFun_comp_weights` ([Mathlib source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean)): the standard simplex as a type of weight vectors, and the description of its weight vectors as the nonnegative vectors with sum $1$.
- `MathlibExt.Analysis.Convex.StdSimplexHull.mem_range_weights_iff`, `.convex_range_weights` and `.convexHull_range_single_eq_range_weights` ([source](../../../MathlibExt/Analysis/Convex/StdSimplexHull.lean)): a vector is the weight vector of a simplex point exactly when it is nonnegative with coordinate sum $1$; that set is convex; and it is the convex hull of the basis vectors `Pi.single i 1`.
- For orientation only: the set-valued `stdSimplex`, `convex_stdSimplex`, `isCompact_stdSimplex` and `convexHull_basis_eq_stdSimplex` in [Mathlib/Analysis/Convex/StdSimplex.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/StdSimplex.lean) are deprecated since 2026-08-29 (the last one with no replacement). New Atlas code does not use them; the three bridge lemmas above restate their content for `Convexity.StdSimplex`.
- Roadmap: [Convex set](../../../blueprint/roadmap/Geometry/convex-geometry/convex-set.md).

### Lesson

A *convex combination* of points $v_1, \dots, v_k$ is $\sum_i \lambda_i v_i$ with $\lambda_i \ge 0$ and $\sum_i \lambda_i = 1$; the *convex hull* of a set is the set of all convex combinations of its finite subsets (Boyd–Vandenberghe §2.1.4). For two points, $\operatorname{conv}\{x, y\} = \{(1 - \theta) x + \theta y : 0 \le \theta \le 1\}$, the segment.

A *lottery* over three outcomes, or a *mixed strategy* over three actions, is a vector $p = (p_1, p_2, p_3)$ with $p \ge 0$ and $p_1 + p_2 + p_3 = 1$. These vectors form the standard simplex $\Delta_3$. The pure strategies are the basis vectors $e_1, e_2, e_3$, and every $p \in \Delta_3$ equals $p_1 e_1 + p_2 e_2 + p_3 e_3$, a convex combination of them; conversely every convex combination of the $e_i$ is nonnegative with sum $1$. So $\Delta_3 = \operatorname{conv}\{e_1, e_2, e_3\}$ (Boyd–Vandenberghe §2.2.4, simplexes).

*A non-vertex mixture.* $p = (\tfrac12, \tfrac14, \tfrac14) = \tfrac12 e_1 + \tfrac14 e_2 + \tfrac14 e_3$ lies in the hull. It is not one of the three vertices, and it is not even an *extreme point* of $\Delta_3$: with $q = (0, \tfrac12, \tfrac12) \in \Delta_3$, $p = \tfrac12 e_1 + \tfrac12 q$, the midpoint of two distinct points of $\Delta_3$.

*Two rejections.* $(-\tfrac12, 1, \tfrac12)$ sums to $1$ but has a negative coordinate; a convex combination of nonnegative vectors is nonnegative, so it is not in $\Delta_3$. $(\tfrac12, \tfrac12, \tfrac12)$ is nonnegative but sums to $\tfrac32$; every convex combination of the $e_i$ sums to $1$, so it is not in $\Delta_3$ either.

*Vertices versus hull.* The vertex set $\{e_1, e_2, e_3\}$ has three elements; its hull is the whole triangle. The point $p$ above is in the hull and not in the vertex set. Confusing the two is the usual error when "the strategy set" is meant to include mixed strategies.

### Warm-up

Show that $\operatorname{conv}\{0, 1\} = [0, 1]$ in $\mathbb{R}$, and that the midpoint $(\tfrac12, \tfrac12)$ of the two basis vectors of $\mathbb{R}^2$ lies in the two-outcome simplex but is not a vertex.

**Solution.** By `convexHull_pair`, $\operatorname{conv}\{0, 1\}$ is the segment $\{(1 - \theta) \cdot 0 + \theta \cdot 1 : \theta \in [0, 1]\} = [0, 1]$. In $\mathbb{R}^2$, $(\tfrac12, \tfrac12) = \tfrac12 e_1 + \tfrac12 e_2$, which is nonnegative with sum $1$; it differs from $e_1 = (1, 0)$ and $e_2 = (0, 1)$, and as the midpoint of $e_1$ and $e_2$ it is not an extreme point.

### Transfer

Prove that $e_1$ is an extreme point of $\Delta_3$, and decide whether $(\tfrac23, \tfrac13, 0)$ is one.

**Solution.** Suppose $e_1 = \lambda q + (1 - \lambda) r$ with $q, r \in \Delta_3$ and $0 < \lambda < 1$. The second coordinate gives $0 = \lambda q_2 + (1 - \lambda) r_2$, a sum of nonnegative terms with positive coefficients, so $q_2 = r_2 = 0$; likewise $q_3 = r_3 = 0$. The sums then force $q_1 = r_1 = 1$, so $q = r = e_1$: $e_1$ is not inside any segment between distinct points of $\Delta_3$. For $(\tfrac23, \tfrac13, 0) = \tfrac23 e_1 + \tfrac13 e_2$: it lies inside the segment from $e_1$ to $e_2$, so it is not extreme. It lies on an edge of the triangle, which shows that "on the boundary" does not mean "vertex".

### Where it is checked

In two coordinates, the test module [MathlibExtTest/Analysis/Convex/StdSimplexHull.lean](../../../MathlibExtTest/Analysis/Convex/StdSimplexHull.lean) (namespace `MathlibExtTest.Analysis.Convex.StdSimplexHull`) proves `mid_mem_convexHull_pair` (with `convexHull_pair`), `mid_mem_simplex`, `mid_not_mem_vertices`, `vertices_ne_convexHull`, `mid_not_mem_extremePoints`, `negative_not_mem_simplex` for $(2, -1)$, `nonsumming_not_mem_simplex` for $(\tfrac12, \tfrac14)$, and `mixture_three_mem_convexHull`. The three-coordinate lesson and the transfer are argued in the text.

## Week 6: feasible polyhedra and attainment

### Objectives

- Write the feasible region of a linear program in inequality form with nonnegative variables, and prove it convex and closed.
- Know that compactness needs boundedness, and use it to get an optimal vertex.
- Pass between free variables and nonnegative variables in both directions.
- Separate *existence of an optimal vertex* from any claim about the simplex method's pivots or termination.

### Prerequisites

This week uses the convention of `MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram` ([source](../../../MathlibExt/Geometry/LinearProgramming.lean), [page](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md)): a program with $m$ variables and $n$ constraints has objective $c \in \mathbb{R}^m$, right-hand side $b \in \mathbb{R}^n$ and an $n \times m$ matrix $A$. (The namespace name is historical; the statements below are proved.)

- `.feasible` ([page](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/feasible.md)) $= \{x : Ax \le b,\ x \ge 0\}$; `.mem_feasible_iff`; `.objective` $x = c \cdot x$.
- `.convex_feasible` ([page](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/convex-feasible.md)), `.isClosed_feasible` ([page](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/is-closed-feasible.md)) and `.isCompact_feasible` ([page](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/is-compact-feasible.md)), which assumes `Bornology.IsBounded lp.feasible`.
- `MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.simplex_algorithm` ([page](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/simplex-algorithm.md)): if the feasible region is nonempty and bounded, some feasible point maximizes the objective and is an extreme point. Despite its name, it states existence of an optimal vertex and nothing about pivoting.
- In the same `LinearProgram` namespace ([source](../../../MathlibExt/Geometry/LinearProgramming/FreeVariables.lean)): `feasible_eq_inter_orthant`, `feasible_eq_stacked`, `splitVar`, `splitFree`, `image_splitVar_feasible_splitFree`, `isOptimal_splitFree_iff` and `isOptimal_posNegSplit`, and the objective-comparison lemma `isMaxOn_splitFree_iff`.

### Lesson

*Convex and closed.* If $x, y$ are feasible and $\lambda \in [0, 1]$, then $A(\lambda x + (1 - \lambda) y) = \lambda Ax + (1 - \lambda) Ay \le \lambda b + (1 - \lambda) b = b$, and $\lambda x + (1 - \lambda) y \ge 0$: the region is convex (`convex_feasible`). It is cut out by non-strict inequalities between continuous functions, so it is closed (`isClosed_feasible`). A closed bounded subset of $\mathbb{R}^m$ is compact (`isCompact_feasible`), a continuous objective attains its maximum on a nonempty compact set, and the maximum is attained at an extreme point (`simplex_algorithm`).

*Free variables and the orthant.* Boyd–Vandenberghe §4.3 writes linear programs in general form, with free variables, and in standard form, with sign constraints, and converts between them by splitting a free variable into two nonnegative parts; §4.3.1 then models examples such as the diet problem. The two forms translate exactly:

1. *Orthant intersection* (`feasible_eq_inter_orthant`): the feasible region is the free polyhedron $\{x : Ax \le b\}$ intersected with $\{x : x \ge 0\}$.
2. *Stacking* (`feasible_eq_stacked`): it is also the free polyhedron of the stacked system $\begin{pmatrix} A \\ -I \end{pmatrix} x \le \begin{pmatrix} b \\ 0 \end{pmatrix}$, whose last rows say $-x_j \le 0$.
3. *Splitting* (`image_splitVar_feasible_splitFree`): conversely, every free polyhedron $\{z : Az \le b\}$ is the image, under $(u, v) \mapsto u - v$, of the nonnegative-variable region $\{(u, v) \ge 0 : Au - Av \le b\}$; a free point $z$ comes from $u = \max(z, 0)$, $v = \max(-z, 0)$. `isOptimal_splitFree_iff` says that a split point is optimal for the split program exactly when it is feasible and its image $u - v$ is optimal for the free program, and `isOptimal_posNegSplit` lifts a feasible free optimum $z$ to the feasible split optimum $(\max(z, 0), \max(-z, 0))$. The older `isMaxOn_splitFree_iff` only compares objective values: Mathlib's `IsMaxOn f s a` does not say that $a \in s$. For example, the split point $(u, v) = (-1, -2)$ maps to the free point $1$, which may be a free optimum, yet $(-1, -2)$ violates $u, v \ge 0$ and is not feasible for the split program.

*Worked: a bounded segment and an unbounded ray.* One variable, one constraint, $A = (1)$, $b = 1$: the region is $[0, 1]$. It is bounded by $1$, hence compact; with $c = 2$ the maximum $2$ is at the vertex $x = 1$, with $c = -1$ the maximum $0$ is at the vertex $x = 0$. Stacked, the region is $\{x : x \le 1,\ -x \le 0\}$. Now one variable and *no* constraints: the region is the ray $[0, \infty)$. It is closed and convex but not bounded, so not compact: the points $x = 1, 2, 3, \dots$ have no convergent subsequence. With $c = 1$ the objective is unbounded and has no maximizer; with $c = -1$ the maximizer $0$ exists anyway. Compactness is sufficient for attainment, not necessary.

*No algorithmic claim.* Nothing here says that the simplex method terminates, how many pivots it takes, or how long an iteration costs. Existence of an optimal vertex is a statement about the polyhedron; a pivoting rule is an algorithm and needs its own theorem.

### Warm-up

For the segment program, show directly that the convex combination of the feasible points $x = \tfrac12$ and $y = 1$ with weight $\lambda = \tfrac13$ is feasible.

**Solution.** $\lambda x + (1 - \lambda) y = \tfrac16 + \tfrac23 = \tfrac56$. It is nonnegative, and $A \cdot \tfrac56 = \tfrac56 \le 1 = b$. The general computation in the lesson gives the same: $\tfrac13 \cdot \tfrac12 + \tfrac23 \cdot 1 \le \tfrac13 \cdot 1 + \tfrac23 \cdot 1 = 1$.

### Transfer

The free polyhedron $\{z \in \mathbb{R} : -1 \le z \le 1\}$ is $\{z : \begin{pmatrix} 1 \\ -1 \end{pmatrix} z \le \begin{pmatrix} 1 \\ 1 \end{pmatrix}\}$. Write its split nonnegative-variable region, show that this region is unbounded even though the free polyhedron is bounded, and say what this means for applying `simplex_algorithm` to the split program.

**Solution.** The split region is $Q = \{(u, v) \ge 0 : u - v \le 1,\ -u + v \le 1\}$, that is, $|u - v| \le 1$. It contains $(t, t)$ for every $t \ge 0$, so it is unbounded, while its image under $u - v$ is $[-1, 1]$. The split region is therefore never compact here, `simplex_algorithm` (which needs a bounded region) does not apply to it, and the correct route is to solve the free problem some other way and lift its optimum with `isOptimal_posNegSplit`, which returns a feasible split optimum. (In general, whenever the split region is nonempty and there is at least one variable, adding $(t, t)$ shows it is unbounded.)

### Where it is checked

[MathlibExtTest/Geometry/LinearProgramming/FreeVariables.lean](../../../MathlibExtTest/Geometry/LinearProgramming/FreeVariables.lean) (namespace `MathlibExtTest.Geometry.LinearProgramming.FreeVariables`): `segmentLP`, `isCompact_feasible_segmentLP`, `exists_optimal_vertex_segmentLP` (through `simplex_algorithm`), `feasible_segmentLP_eq_stacked`, `neg_one_free_not_feasible`, `rayLP` with `not_isCompact_feasible_rayLP`, and `split_point`, `split_optimal`.

## Week 7: primal and dual linear programs

### Objectives

- Write the dual of a linear program in inequality form and interpret dual variables as resource prices.
- Prove weak duality and use a dual-feasible vector as an upper bound on welfare.
- Show that an infeasible dual vector certifies nothing.

### Prerequisites

From this week on, the convention is that of `MathlibExt.Analysis.Convex.LPWeakDuality` and `MathlibExt.Analysis.Convex.LPDuality`: a real $m \times n$ matrix $A$, $b \in \mathbb{R}^m$, $c \in \mathbb{R}^n$, so $n$ variables and $m$ constraints.

$$\text{(P)}\ \max\{c \cdot x : x \ge 0,\ Ax \le b\}, \qquad \text{(D)}\ \min\{b \cdot y : y \ge 0,\ A^{\mathsf T} y \ge c\}.$$

- `MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality` ([source](../../../MathlibExt/Analysis/Convex/LinearProgrammingWeakDuality.lean), [page](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/weak-linear-programming-duality.md)): for feasible $x$ and $y$, $c \cdot x \le b \cdot y$.

### Lesson

*Prices for resources.* Suppose someone offers to buy the workshop's resources: $y_1$ per hour of labor and $y_2$ per unit of wood. The workshop sells only if each product's resources are worth at least its profit: a chair's labor and wood are worth $y_1 + 2 y_2 \ge 3$, a table's $y_1 + y_2 \ge 2$. These are the constraints $A^{\mathsf T} y \ge c$. The buyer wants to pay as little as possible for the whole stock, $4 y_1 + 5 y_2 = b \cdot y$. That is (D).

*Weak duality.* For feasible $x$ and $y$,

$$c \cdot x \le (A^{\mathsf T} y) \cdot x = y \cdot (A x) \le y \cdot b.$$

The first step uses $x \ge 0$ and $A^{\mathsf T} y \ge c$; the second is the transpose identity; the third uses $y \ge 0$ and $Ax \le b$. Every hypothesis is used once. Williamson–Shmoys, Appendix A, Theorem A.1 (pp. 455–456 of the electronic edition) proves the same chain for their pair, $\min\{c^{\mathsf T} x : Ax \ge b,\ x \ge 0\}$ and $\max\{b^{\mathsf T} y : A^{\mathsf T} y \le c,\ y \ge 0\}$. Their primal is a minimization, so their inequality points the other way; exchanging the roles of the two programs (and transposing $A$) turns their pair into ours. Either way, *any* feasible point of one program bounds the objective of the other.

*A welfare bound.* $y = (1, 1)$: $A^{\mathsf T} y = (1 + 2,\ 1 + 1) = (3, 2) \ge c$, and $y \ge 0$, so $y$ is dual feasible and every production plan earns at most $b \cdot y = 4 + 5 = 9$.

*Breaking it.* $y = (1, 0)$ gives $b \cdot y = 4$. It is not dual feasible: $A^{\mathsf T} y = (1, 1)$, and $1 < 3$. The "bound" $4$ is false, because the plan $x = (1, 3)$ is feasible ($1 + 3 = 4 \le 4$, $2 + 3 = 5 \le 5$) and earns $3 + 6 = 9 > 4$. The dual feasibility hypothesis of weak duality cannot be dropped.

### Warm-up

Check that $y = (0, 2)$ and $y = (3, 0)$ are dual feasible and compute the bounds they give.

**Solution.** $y = (0, 2)$: $A^{\mathsf T} y = (4, 2) \ge (3, 2)$, bound $b \cdot y = 10$. $y = (3, 0)$: $A^{\mathsf T} y = (3, 3) \ge (3, 2)$, bound $12$. Both are valid and weaker than $9$.

### Transfer

Show that $y = (\tfrac12, 1)$ is not dual feasible and that its value is not an upper bound. Then explain why the bound $9$ cannot be improved by any dual vector.

**Solution.** $A^{\mathsf T} y = (\tfrac12 + 2,\ \tfrac12 + 1) = (\tfrac52, \tfrac32)$, and $\tfrac52 < 3$, so $y$ is infeasible. Its value $b \cdot y = 2 + 5 = 7$ is beaten by the feasible plan $(1, 3)$ with profit $9$. No dual-feasible $y'$ can have $b \cdot y' < 9$: weak duality applied to $x = (1, 3)$ gives $9 = c \cdot x \le b \cdot y'$. So $9$ is the least upper bound, and $(1, 3)$ and $(1, 1)$ are both optimal. Week 8 turns this observation into a theorem.

### Where it is checked

The workshop program is the test module of week 9 (`welfare_le_nine` and `rejectedCertificates`). The hand computations of this week use only weak duality.

## Week 8: strong duality and complementary slackness

### Objectives

- State strong duality with its hypotheses (primal feasible, objective bounded above) and its conclusion (both optima attained, values equal).
- Derive the duality-gap identity and the complementary slackness criterion.
- Construct an equal-objective certificate in which some slack is positive, an instance with a strictly positive gap, and boundary instances where the hypotheses fail.

### Prerequisites

- `MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality` ([source](../../../MathlibExt/Analysis/Convex/LinearProgrammingDuality.lean), [page](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/strong-linear-programming-duality.md)): if some $x \ge 0$ has $Ax \le b$ and $c \cdot x$ is bounded above over all such $x$, there are a primal-feasible $x$ and a dual-feasible $y$ with $c \cdot x = b \cdot y$.
- `MathlibExt.Analysis.Convex.LPCertificate.feasible_pair_equal_objectives_optimal` ([source](../../../MathlibExt/Analysis/Convex/LinearProgrammingCertificate.lean), [page](../../../blueprint/roadmap/Analysis/not-yet-classified/feasible-pair-equal-objectives-optimal.md)): a feasible pair with equal objectives is optimal for both problems.
- `MathlibExt.Analysis.Convex.LPDuality.dualityGap_eq_slackProducts` and `MathlibExt.Analysis.Convex.LPDuality.objectives_eq_iff_complementarySlackness` ([source](../../../MathlibExt/Analysis/Convex/LinearProgrammingSlackness.lean)): the gap identity below, and the equivalence of equal objectives with complementary slackness for a feasible pair.

### Lesson

*The gap identity.* For any $x$ and $y$,

$$b \cdot y - c \cdot x = y \cdot (b - Ax) + x \cdot (A^{\mathsf T} y - c),$$

because $y \cdot Ax = x \cdot A^{\mathsf T} y$ cancels. For a feasible pair every factor is nonnegative: $y \ge 0$, $b - Ax \ge 0$, $x \ge 0$, $A^{\mathsf T} y - c \ge 0$. So the gap is a sum of nonnegative products, and it is zero exactly when every product vanishes:

$$y_i (b - Ax)_i = 0 \text{ for every constraint } i, \qquad x_j (A^{\mathsf T} y - c)_j = 0 \text{ for every variable } j.$$

This is complementary slackness (Boyd–Vandenberghe §5.5.2): a resource with a positive price is used up, and a product that is made earns exactly the value of its resources. If the primal LP is feasible and its objective is bounded above, a dual vector closes the gap. Boyd–Vandenberghe §5.2.3 gives the general strong-duality criterion; §5.2.4 applies it to LPs, and Exercise 5.23 derives LP duality in inequality form.

*One equal pair versus every optimal pair.* `strong_linear_programming_duality` gives *existence*: some feasible pair $(x_0, y_0)$ has $c \cdot x_0 = b \cdot y_0$. Williamson–Shmoys, Appendix A, Theorem A.2 states it for *every* pair of optimal solutions, and Corollary A.3 states complementary slackness as "feasible solutions obey the conditions if and only if they are optimal". The two forms are equivalent by a sandwich. If $x^*$ is any primal optimum and $y^*$ any dual optimum, then

$$c \cdot x^* \ge c \cdot x_0 = b \cdot y_0 \ge b \cdot y^* \ge c \cdot x^*,$$

using optimality of $x^*$, the equal pair, optimality of $y^*$ (a minimization), and weak duality. So all four values coincide, and every optimal pair has zero gap, hence satisfies complementary slackness. Conversely, a feasible pair with equal objectives is optimal by `feasible_pair_equal_objectives_optimal`.

*An equal certificate with a positive slack.* Add a third constraint to the workshop, a finishing capacity of three chairs: $s \le 3$. Now $A$ has rows $(1, 1), (2, 1), (1, 0)$ and $b = (4, 5, 3)$. Take $x = (1, 3)$ and $y = (1, 1, 0)$. Primal: slacks $b - Ax = (0, 0, 2)$, all nonnegative. Dual: $A^{\mathsf T} y = (1 + 2 + 0,\ 1 + 1 + 0) = (3, 2) = c$, and $y \ge 0$. Objectives: $c \cdot x = 9$ and $b \cdot y = 4 + 5 + 0 = 9$. The finishing constraint has slack $2 > 0$, and its price is $0$, so its product $0 \cdot 2$ vanishes; every other product has a zero factor too. By `feasible_pair_equal_objectives_optimal`, both are optimal.

*A strictly positive gap.* In the two-constraint workshop take $x = (1, 2)$ (profit $7$) and $y = (1, 1)$ (value $9$). The slacks are $b - Ax = (4 - 3,\ 5 - 4) = (1, 1)$ and $A^{\mathsf T} y - c = (0, 0)$, so the identity gives $1 \cdot 1 + 1 \cdot 1 + 0 = 2 = 9 - 7$. Here $y_1 > 0$ while labor is not used up, so complementary slackness fails for this pair. We know that $x$ is suboptimal because $(1,3)$ attains $9$ and $y=(1,1)$ is dual-optimal. A positive gap against an arbitrary feasible price would not, by itself, establish suboptimality of $x$.

*Where the hypotheses fail.* (i) *Unbounded primal:* one variable, $A = (-1)$, $b = 1$, $c = 1$. Every $x \ge 0$ is feasible and $c \cdot x = x$ is unbounded, so the boundedness hypothesis of strong duality fails. The dual asks for $y \ge 0$ with $-y \ge 1$, which is impossible; weak duality already predicted this, since a dual-feasible $y$ would bound the primal. (ii) *Both infeasible:* $A = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$, $b = (-1, -1)$, $c = (1, 1)$. Adding the primal constraints gives $0 \le -2$, and adding the dual constraints $y_1 - y_2 \ge 1$, $-y_1 + y_2 \ge 1$ gives $0 \ge 2$. Strong duality's feasibility hypothesis fails and the theorem says nothing.

*What is and is not credited.* The roadmap page [Complementary slackness and the feasibility–boundedness trichotomy](../../../blueprint/roadmap/Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/complementary-slackness-and-the-lp-trichotomy.md) states four parts. The lemmas of this week prove part (i), complementary slackness. Part (ii) follows from weak duality, part (iii) is the attainment of strong duality, and part (iv) needs the Farkas alternative, which this course does not formalize. The compound page remains a planned page; these lemmas are not a proof of it.

### Warm-up

Verify the gap identity for the workshop with $x = (0, 0)$ and $y = (1, 1)$.

**Solution.** $c \cdot x = 0$ and $b \cdot y = 9$, so the gap is $9$. The slacks are $b - Ax = (4, 5)$, with $y \cdot (4, 5) = 9$, and $A^{\mathsf T} y - c = (0, 0)$. The identity reads $9 = 9 + 0$.

### Transfer

In the three-constraint workshop, use complementary slackness to find every dual vector that certifies $x = (1, 3)$ optimal.

**Solution.** Both $x_j > 0$, so the dual constraints must hold with equality: $y_1 + 2 y_2 + y_3 = 3$ and $y_1 + y_2 = 2$. The third primal constraint has slack $2 > 0$, so $y_3 = 0$. Then $y_1 + 2 y_2 = 3$ and $y_1 + y_2 = 2$ give $y_2 = 1$, $y_1 = 1$. The only candidate is $(1, 1, 0)$; it is nonnegative, hence dual feasible, and it certifies optimality. Had the solution of the equations had a negative coordinate, no certificate would exist and $x$ would not be optimal.

### Where it is checked

The gap identity and the equivalence are the two lemmas listed under Prerequisites. The numerical instances are argued in the text; week 9 checks the two-constraint workshop exactly.

## Week 9: exact certificates and resource allocation

### Objectives

- Run an exact rational certificate check by hand and in Lean.
- State what acceptance proves: feasibility over the reals, a gap in $[0, \varepsilon]$, and a bound against every real competitor; and at $\varepsilon = 0$, optimality of both.
- Reject a false price and a negative gap budget, and say what the checker does not do.

### Prerequisites

- `MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap` ([source](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean), [topic](../../../blueprint/roadmap/Analysis/convex-analysis-and-variations/rational-lp-gap-checker/README.md)): `checksLPGap m n A b c x y ε : Bool` for rational data.
- `.checksLPGap_eq_true_iff` ([page](../../../blueprint/roadmap/Analysis/convex-analysis-and-variations/rational-lp-gap-checker/checks-lpgap-eq-true-iff.md)): acceptance is exactly the six checks $x \ge 0$, $Ax \le b$, $y \ge 0$, $A^{\mathsf T} y \ge c$, $0 \le b \cdot y - c \cdot x$ and $b \cdot y - c \cdot x \le \varepsilon$.
- `.real_feasible_and_gap_le_of_checks` ([page](../../../blueprint/roadmap/Analysis/convex-analysis-and-variations/rational-lp-gap-checker/real-feasible-and-gap-le-of-checks.md)): acceptance gives the six facts for the real casts and, for every real $z \ge 0$ with $Az \le b$, the bound $c \cdot z \le c \cdot x + \varepsilon$.
- `.optimal_of_checks_zero` ([page](../../../blueprint/roadmap/Analysis/convex-analysis-and-variations/rational-lp-gap-checker/optimal-of-checks-zero.md)): acceptance at $\varepsilon = 0$ gives primal and dual optimality over the reals.

### Lesson

The workshop's planner reports the plan $x = (1, 3)$ and the prices $y = (1, 1)$, all rational, and claims the plan is optimal. An auditor who does not trust the planner's software runs six exact comparisons with $\varepsilon = 0$:

| Check | Computation | Result |
|---|---|---|
| $x \ge 0$ | $1 \ge 0$, $3 \ge 0$ | pass |
| $Ax \le b$ | $(1 + 3,\ 2 + 3) = (4, 5) \le (4, 5)$ | pass |
| $y \ge 0$ | $1 \ge 0$, $1 \ge 0$ | pass |
| $A^{\mathsf T} y \ge c$ | $(1 + 2,\ 1 + 1) = (3, 2) \ge (3, 2)$ | pass |
| $0 \le b \cdot y - c \cdot x$ | $9 - 9 = 0$ | pass |
| $b \cdot y - c \cdot x \le \varepsilon$ | $0 \le 0$ | pass |

`checksLPGap 2 2 A b c x y 0` returns `true`. By `optimal_of_checks_zero` the plan earns at least as much as *every real* feasible plan, not only rational ones, and the prices are an optimal dual solution. The guarantee is one inequality per real competitor, derived from weak duality, so no list of competitors is ever enumerated.

*Rejections.* (i) *A false price* $y = (1, 0)$: the fourth check fails, since $A^{\mathsf T} y = (1, 1)$ and $1 < 3$; the fifth fails too, since $b \cdot y - c \cdot x = 4 - 9 = -5 < 0$. (ii) *A negative gap budget*: with the correct $x$ and $y$ and $\varepsilon = -1$, the sixth check asks $0 \le -1$ and fails. Because the fifth check demands a nonnegative gap, no certificate passes with $\varepsilon < 0$.

*Why an exact pair exists.* For rational data, real primal feasibility and an upper bound on the objective over every real feasible plan suffice. [`exists_checksLPGap_zero`](../../../MathlibExt/Analysis/Convex/RationalLPOptimality.lean) proves that some rational primal and dual vectors pass at zero gap. Real strong duality supplies a real point in the joint system of feasibility and equal objectives. Its constraints have rational coefficients, so [rational feasibility](../../../MathlibExt/Analysis/Convex/RationalLinearFeasibility.lean) supplies a rational point of the same system. The theorem does not say that all optimizers are rational, or that one can be found in polynomial time. In the [checked example](../../../MathlibExtTest/Analysis/Convex/RationalLPOptimality.lean) maximizing $x$ subject to $2x\le1$, $x\ge0$, both the quantity and the price must equal $1/2$: one cannot demand integers instead.

*What the checker does not do.* It does not find $x$ or $y$: solving the program is someone else's job, and the checker only decides whether the submitted pair is a certificate. It has no certificate form for infeasibility or unboundedness. It says nothing about running time; it is a finite list of rational sums and comparisons.

### Warm-up

The planner instead reports $x = (1, 2)$ with the same prices. For which $\varepsilon$ is the pair accepted, and what does acceptance then prove?

**Solution.** The first four checks pass ($Ax = (3, 4) \le (4, 5)$). The gap is $9 - 7 = 2$, so the pair is accepted exactly when $\varepsilon \ge 2$; with $\varepsilon = 1$ it is rejected. At $\varepsilon = 2$, `real_feasible_and_gap_le_of_checks` proves that every real feasible plan earns at most $c \cdot x + 2 = 9$: the plan is within $2$ of optimal.

### Transfer

Encode the degree-constrained matching program of the triangle (week 11) as a checker instance and certify its optimum. The three edges are $e_0 = \{0, 1\}$, $e_1 = \{1, 2\}$, $e_2 = \{0, 2\}$; the variables are the edge weights; the constraint at each vertex says the weights of its edges sum to at most $1$; maximize the total weight.

**Solution.** Rows are vertices, columns are edges. Vertex $0$ lies on $e_0$ and $e_2$, vertex $1$ on $e_0$ and $e_1$, vertex $2$ on $e_1$ and $e_2$:

$$A = \begin{pmatrix} 1 & 0 & 1 \\ 1 & 1 & 0 \\ 0 & 1 & 1 \end{pmatrix}, \quad b = (1, 1, 1), \quad c = (1, 1, 1).$$

Take $x = y = (\tfrac12, \tfrac12, \tfrac12)$. Then $Ax = (1, 1, 1) \le b$; $A^{\mathsf T} y$ has entry $\tfrac12 + \tfrac12 = 1$ for each edge (each edge has two endpoints), so $A^{\mathsf T} y \ge c$; and $c \cdot x = b \cdot y = \tfrac32$. The checker accepts at $\varepsilon = 0$, so $\tfrac32$ is the optimum against every real competitor. Changing $y$ to $(\tfrac12, \tfrac12, 0)$ makes the column of $e_1$ sum to $\tfrac12 < 1$, and the pair is rejected. This is the second exact acceptance case of the course.

### Where it is checked

The workshop is in the [rational checker test suite](../../../MathlibExtTest/Analysis/Convex/RationalLPCertificate.lean) (namespace `MathlibExtTest.Analysis.Convex.RationalLPCertificate.ResourcePrices`): `pricesCertify` (acceptance), `welfare_le_nine` (every real competitor earns at most $9$), `optimum_attained`, and `rejectedCertificates` (the price $(1, 0)$ and the negative gap budget). The [capstone client](../examples/EconCSMethodsCapstone.lean) runs the triangle checker on both price vectors and proves the fractional and integral optima from the graph modules.
