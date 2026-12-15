# Matroid polytope separation via submodular minimization

Testing membership and finding a violated rank inequality for a matroid polytope or polymatroid reduces directly to minimizing a single submodular function $g_x(S) = f(S) - x(S)$.

Let $E$ be a finite set, let $f : 2^E \to \mathbb{R}$ be a monotone submodular function with $f(\emptyset) = 0$ (in particular $f = r_M$, the rank function of a finite matroid $M$), and let $x \in \mathbb{R}_{\ge 0}^E$. Define the set function $g_x : 2^E \to \mathbb{R}$ by

$$
g_x(S) = f(S) - x(S) = f(S) - \sum_{e \in S} x_e \qquad (S \subseteq E).
$$

1. $g_x$ is submodular on $2^E$ with $g_x(\emptyset) = 0$, so $\min_{S \subseteq E} g_x(S) \le 0$.
2. $x \in P_+(f)$ if and only if $\min_{S \subseteq E} g_x(S) = 0$.
3. Whenever $x \notin P_+(f)$, any minimizer $S^* \in \arg\min_{S \subseteq E} g_x(S)$ satisfies $g_x(S^*) < 0$, so the rank inequality $y(S^*) \le f(S^*)$ strictly separates $x$ from $P_+(f)$ (and yields a maximally violated rank inequality).

For a matroid $M = (E, \mathcal{I})$, the same equivalence tests membership in $P(M)$ (and in $B(M)$ after checking $x(E) = r_M(E)$) in polynomial time using any polynomial-time submodular function minimization algorithm (or Cunningham's 1984 augmenting-path algorithm specialized to matroids).

## Proof idea

Since $S \mapsto -x(S)$ is modular (both submodular and supermodular), adding it to the submodular function $f$ preserves submodularity, and $g_x(\emptyset) = f(\emptyset) - 0 = 0$. By Edmonds' matroid polytope theorem (and the definition of $P_+(f)$), a nonnegative vector $x$ belongs to $P_+(f)$ if and only if $f(S) - x(S) \ge 0$ for all $S \subseteq E$, which holds if and only if $\min_{S \subseteq E} g_x(S) = 0$. If the minimum is negative at $S^*$, then $x(S^*) > f(S^*) \ge y(S^*)$ for every $y \in P_+(f)$.

## Depends on

- [Edmonds' matroid polytope theorem](edmonds-matroid-polytope-theorem.md)
- [Polymatroids and submodular base polyhedra](polymatroid-and-base-polyhedron.md)

## Proof depends on

- [Edmonds' matroid polytope theorem](edmonds-matroid-polytope-theorem.md)
- [Submodular set function](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/maximum-n-times-coverage/is-submodular.md)
- [Polynomial-time submodular minimization via the ellipsoid method](../submodular-optimization/gls-ellipsoid-submodular-minimization.md)

## Sources

- W. H. Cunningham, "Testing membership in matroid polyhedra", *Journal of Combinatorial Theory, Series B* 36(2) (1984), 161–188, <https://doi.org/10.1016/0095-8956(84)90023-6>
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, 2nd corrected ed., Algorithms and Combinatorics 2, Springer, 1993, §10.2, pp. 315–318, <https://doi.org/10.1007/978-3-642-78240-4>
