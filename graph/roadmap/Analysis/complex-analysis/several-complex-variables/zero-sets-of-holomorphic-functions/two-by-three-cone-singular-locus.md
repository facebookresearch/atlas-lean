# Pure dimension and singular locus of the two-by-three cone

Let $X\subseteq\mathbb C^6$ be the set of complex $2\times3$ matrices of rank at most one. For an integer $0\le k\le 6$, a point $p\in X$ is *regular of dimension* $k$ if, after permuting the six coordinates, there are open sets $U\subseteq\mathbb C^k$ and $V\subseteq\mathbb C^{6-k}$ with $p\in U\times V$ and a holomorphic map $h:U\to V$ such that

$$X\cap(U\times V)=\{(z,h(z)):z\in U\}.$$

A point of $X$ with no such description for any $k$ is singular. Lebl (Example 6.6.2) identifies the origin as the only singular point of $X$. At each nonzero point of $X$ the only possible $k$ is four. In other words, $X$ has pure complex dimension four (every regular point has that dimension), codimension two and singular locus $\{0\}$.

## Depends on

- [Minor equations and holomorphic charts for the two-by-three cone](two-by-three-cone-charts.md): the analytic set $X$ and its nonzero pivot charts.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the graph maps are complex differentiable on their domains.

## Proof depends on

- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): derivatives of the changes of graph coordinates.

## Expansion

Separate uniqueness of the number of graph coordinates on overlapping charts from the obstruction at zero, including the case $k=6$.

## Related topics

- [Dimension of the tangent space to the fixed-rank locus](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/finrank-tangent-space.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=189), version 4.5 (December 9, 2026), §6.6, Example 6.6.2, printed p. 189. The example states the singular-point and two-equation assertions without proof. For regular points and pure dimension see §6.5, Definitions 6.5.5 and 6.5.7, pp. 185–186.
