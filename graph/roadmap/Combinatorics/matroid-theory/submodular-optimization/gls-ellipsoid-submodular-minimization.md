# Polynomial-time submodular minimization via the ellipsoid method

Minimizing an integer-valued submodular function given by a value oracle reduces via its convex Lovász extension and greedy subgradient evaluation to convex minimization over the unit cube, solvable in polynomial time by the ellipsoid method.

Let $E$ be a finite set of size $n \ge 1$, and let $f : 2^E \to \mathbb{Z}$ be a submodular function with $f(\emptyset) = 0$ accessed through a value oracle, with magnitude bound $M = \max(1, \max_{S \subseteq E} |f(S)|)$.

1. (**Exact subgradient oracle for $\hat{f}$**) At any query point $x \in [0, 1]^E$, sorting the coordinates of $x$ and making $n$ calls to the value oracle computes both $\hat{f}(x)$ and a greedy extreme base $w \in B(f) \cap \partial \hat{f}(x)$ via Edmonds' polymatroid greedy theorem.
2. (**Weakly and strongly polynomial ellipsoid SFM**) Running the ellipsoid method to minimize $\hat{f}(x)$ over $[0, 1]^E$ (using the subgradient $w$ as a separating hyperplane for sublevel sets) until obtaining $x \in [0, 1]^E$ with $\hat{f}(x) < \min_{y \in [0, 1]^E} \hat{f}(y) + 1$ (guaranteed once the $\ell_\infty$-distance to an optimum is strictly below $1 / (2 n M)$), and outputting the best candidate among $S_0 = \emptyset$ and the upper level sets $S_i = \{ e : x_e \ge x_{\pi(i)} \}$ ($i = 1, \dots, n$), finds an exact minimizer $S^* \in \arg\min_{S \subseteq E} f(S)$ in time and oracle calls polynomial in $n$ and $\log M$ (and in strongly polynomial time $\operatorname{poly}(n)$ via the Grötschel–Lovász–Schrijver strongly polynomial ellipsoid framework).

## Proof idea

By Lovász's convexity characterization, $\hat{f}$ is convex on $[0, 1]^E$ with minimum equal to $\min_{S \subseteq E} f(S) \in \mathbb{Z}$, and at every query point $x$, the greedy base $w^* \in B(f)$ satisfies $\hat{f}(y) \ge (w^*)^\top y$ for all $y \in [0, 1]^E$ with equality at $x$, so $w^* \in \partial \hat{f}(x)$ gives a valid separation cut for the sublevel set $\{ y : \hat{f}(y) \le \hat{f}(x) \}$. Since $\hat{f}$ is Lipschitz with respect to $\|\cdot\|_\infty$ with constant at most $2 n M$, any point $x \in [0, 1]^E$ within $\ell_\infty$-distance $\varepsilon < 1 / (2 n M)$ of a minimizer satisfies $\hat{f}(x) < \min_S f(S) + 1$; by Lovász's convexity theorem, some $S_i$ ($0 \le i \le n$, including $S_0 = \emptyset$) satisfies $f(S_i) \le \hat{f}(x) < \min_S f(S) + 1$, and integrality of $f$ forces $f(S_i) = \min_S f(S)$.

## Depends on

- [Lovász's convexity characterization of submodularity](lovasz-extension-convexity-theorem.md)
- [The ellipsoid method finds a point](../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/ellipsoid-method/ellipsoid-run-finds-point.md)

## Proof depends on

- [Lovász's convexity characterization of submodularity](lovasz-extension-convexity-theorem.md)
- [Edmonds' polymatroid greedy theorem](../matroid-polytopes-and-polymatroids/edmonds-polymatroid-greedy-theorem.md)
- [The ellipsoid method finds a point](../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/ellipsoid-method/ellipsoid-run-finds-point.md)

## Sources

- M. Grötschel, L. Lovász, and A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", *Combinatorica* 1(2) (1981), 169–197 (§4), <https://doi.org/10.1007/BF02579273>
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, 2nd corrected ed., Algorithms and Combinatorics 2, Springer, 1993, Ch. 10 (§10.1–10.3), <https://doi.org/10.1007/978-3-642-78240-4>
