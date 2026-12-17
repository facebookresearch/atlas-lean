# Karmarkar's projective interior-point algorithm

Karmarkar's projective method solves a linear program with $n$ variables and input length $L$ in $O(n^{3.5} L)$ arithmetic operations on numbers of $O(L)$ bits, by projective rescalings that decrease a logarithmic potential function by a constant in every iteration when the canonical optimum is zero.

**Theorem (Karmarkar, 1984).** *Canonical form.* Let $\bar A \in \mathbb{Z}^{k \times N}$ and $\bar c \in \mathbb{Z}^{N}$ with $N \ge 2$, let $P = \{y \in \mathbb{R}^N : \bar A y = 0,\ y \ge 0,\ \sum_j y_j = 1\}$ and $a_0 = e/N$, and assume $\bar A a_0 = 0$, $\bar c^{\mathsf T} y \ge 0$ for every $y \in P$, and $\bar c^{\mathsf T} a_0 > 0$. For $y \in P$ with $y > 0$ and $\bar c^{\mathsf T} y > 0$ let

$$
f(y) = \sum_{j=1}^{N} \ln \frac{\bar c^{\mathsf T} y}{y_j} .
$$

Karmarkar's projective step with step parameter $1/4$ maps such an iterate $y^{(k)}$ to a point $y^{(k+1)} > 0$ of $P$, starting from $y^{(0)} = a_0$, and:

1. at every step, either $f(y^{(k+1)}) \le f(y^{(k)}) - 1/8$, or $\min_{y \in P} \bar c^{\mathsf T} y > 0$;
2. if $\min_{y \in P} \bar c^{\mathsf T} y = 0$, then for every integer $q \ge 1$, some iterate among the first $O(N(q + \log N))$ satisfies $\bar c^{\mathsf T} y \le 2^{-q}\, \bar c^{\mathsf T} a_0$ (or has objective value $0$, where the method stops with an optimum).

The algorithm stops and reports that the canonical minimum is positive as soon as a step fails to decrease $f$ by $1/8$; by item 1 this report is correct, and it never occurs when the minimum is $0$.

*General programs.* There is an algorithm that, given a linear program $\min\{c^{\mathsf T} x : A x \ge b,\ x \ge 0\}$ with $A \in \mathbb{Z}^{m \times n}$, $b \in \mathbb{Z}^m$, $c \in \mathbb{Z}^n$, $m = O(n)$ and total binary encoding length $L$, either returns an optimal solution or correctly reports that the program has no finite optimum, meaning that it is infeasible or unbounded (without saying which), using $O(n^{3.5} L)$ arithmetic operations on rational numbers each of binary length $O(L)$.

## Expansion

One step maps the current interior point $y$ to the barycenter by the projective transformation $z \mapsto D^{-1} z / (e^{\mathsf T} D^{-1} z)$ with $D = \operatorname{diag}(y)$, minimizes the transformed linear objective over the ball of radius $\tfrac14 r$, $r = 1/\sqrt{N(N-1)}$ the inscribed radius of the simplex, intersected with the transformed affine space (one orthogonal projection), and maps back. The decrease of the potential is proved by comparing the transformed objective at the ball's optimum with its value at the image of a zero-objective point of $P$: this is where the hypothesis $\min_P \bar c^{\mathsf T} y = 0$ enters, and when the decrease fails, the contrapositive certifies that the minimum is positive. Item 2 follows because $-\sum_j \ln y_j \ge N \ln N$ on the simplex, with equality at $a_0$, so $N \ln(\bar c^{\mathsf T} y^{(k)}/\bar c^{\mathsf T} a_0) \le f(y^{(k)}) - f(a_0) \le -k/8$ while the decrease holds.

Reduction of a general program: combine the primal and dual constraints with the equation $c^{\mathsf T} x = b^{\mathsf T} u$, which is feasible exactly when the program has a finite optimum (strong duality); add slacks and an artificial variable $\lambda$ with a known strictly interior starting point, so that the minimum of $\lambda$ is $0$ exactly when that system is feasible; and apply a projective transformation of the positive orthant onto a simplex to reach the canonical form in $N = O(n)$ variables with encoding length $O(L)$. If the canonical minimum is $0$, the vertices of $P$ have rational coordinates of encoding length $O(L)$, so every vertex value is $0$ or at least $2^{-O(L)}$; after $O(N L)$ steps the objective is below this gap, and purification (moving to a vertex without increasing the objective) gives an exact optimum, from which an optimal solution of the original program is read off. If the canonical minimum is positive, its value is at least $2^{-O(L)}$, so a failed decrease is detected within $O(N L)$ steps, and the original program has no finite optimum. The source does not distinguish infeasibility from unboundedness; doing so requires a separate step, such as running the same method on the feasibility system $\{A x \ge b,\ x \ge 0\}$ alone, which is not part of the theorem. Rounded arithmetic with $O(L)$ bits preserves the potential decrease, and rank-one updates of an approximate projection give amortized $O(N^{2.5})$ operations per step.

Key unstated prerequisites needed before this node is ready for formalization:

- Strong linear programming duality, used to combine primal and dual into one feasibility problem.
- The projective transformation of the simplex, the inscribed-ball radius, and the behaviour of the potential under one step.
- The potential-decrease dichotomy (decrease by $1/8$, or a certificate that the canonical minimum is positive).
- The vertex-value gap $2^{-O(L)}$, purification to a vertex of a polytope, and the analysis of rounded arithmetic.

## Depends on

None.

## Proof depends on

- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/strong-linear-programming-duality.md)
- [Linear programs are solvable in polynomial time](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)

## Sources

- N. Karmarkar, "A new polynomial-time algorithm for linear programming", Combinatorica 4(4) (1984), 373–395, [https://doi.org/10.1007/bf02579150](https://doi.org/10.1007/bf02579150) (canonical form and its assumptions in Section 2.1; the algorithm with the failed-decrease test of Step 2 in Section 2.3; Theorems 1 and 2 in Section 3.1, proved in Section 4; the reduction of a standard-form program, which concludes "infeasible or unbounded" in the positive-minimum case, in Section 5; the $O(n^{3.5} L)$ bound in the abstract and Section 1.6, with the incremental solution of the linear systems in Section 6).
