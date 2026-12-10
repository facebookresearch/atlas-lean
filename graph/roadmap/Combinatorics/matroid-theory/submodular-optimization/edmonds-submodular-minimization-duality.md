# Edmonds' submodular function minimization duality theorem

The minimum value of any submodular function $f$ with $f(\emptyset) = 0$ equals the maximum of the sum of negative coordinates $x^-(E) = \sum_{e \in E} \min(x_e, 0)$ over the base polyhedron $B(f)$, with an integral dual maximizer whenever $f$ is integer-valued.

Let $E$ be a finite set and let $f : 2^E \to \mathbb{R}$ be submodular with $f(\emptyset) = 0$. For $x \in \mathbb{R}^E$, define its negative part $x^- \in \mathbb{R}_{\le 0}^E$ by $x^-(e) = \min(x_e, 0)$ and write $x^-(E) = \sum_{e \in E} \min(x_e, 0)$. Then

$$
\min_{S \subseteq E} f(S) = \max_{x \in B(f)} x^-(E) = \max \bigl\{ y(E) : y \in P(f),\; y \le 0 \bigr\}.
$$

Moreover, if $f$ is integer-valued, then the maximum over $B(f)$ is attained by an integral vector $x^* \in B(f) \cap \mathbb{Z}^E$.

## Proof idea

For weak duality, every $x \in B(f)$ and every $S \subseteq E$ satisfy $x^-(E) \le x^-(S) \le x(S) \le f(S)$. For strong duality, apply Edmonds' polymatroid intersection theorem to $f_1 = f$ and the zero submodular function $f_2 \equiv 0$ (whose submodular polyhedron is $P(f_2) = \mathbb{R}_{\le 0}^E$):

$$
\max \bigl\{ y(E) : y \in P(f) \cap \mathbb{R}_{\le 0}^E \bigr\} = \min_{S \subseteq E} \bigl( f(S) + 0 \bigr) = \min_{S \subseteq E} f(S),
$$

with an integral maximizer $y^* \in P(f) \cap \mathbb{Z}_{\le 0}^E$ when $f$ is integer-valued. Any $y \in P(f)$ with $y \le 0$ extends to a base $x \in B(f)$ with $x \ge y$ (preserving integrality by greedy augmentation on $f - y$), which satisfies $x^-(E) \ge y(E)$ and therefore attains equality. Alternatively, the identity follows by Sion/LP minimax duality applied to $\min_{z \in [0,1]^E} \max_{x \in B(f)} x^\top z$ via Lovász's theorem.

## Depends on

- [Polymatroids and submodular base polyhedra](../matroid-polytopes-and-polymatroids/polymatroid-and-base-polyhedron.md)

## Proof depends on

- [Lovász's convexity characterization of submodularity](lovasz-extension-convexity-theorem.md)
- [Edmonds' polymatroid greedy theorem](../matroid-polytopes-and-polymatroids/edmonds-polymatroid-greedy-theorem.md)
- [Edmonds' polymatroid intersection theorem](../matroid-polytopes-and-polymatroids/edmonds-polymatroid-intersection-theorem.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §4.2, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, Ch. 44–45 (§44.1 and §45.1), <https://link.springer.com/book/9783540443896>
