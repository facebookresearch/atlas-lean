# The sum of a power series is continuous on its disc of convergence

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$ whose radius of convergence $R$ satisfies $R > 0$ (possibly $R = \infty$), and let $D = \{z \in \mathbb{C} : |z - z_0| < R\}$ be its open disc of convergence ($D = \mathbb{C}$ when $R = \infty$). Then the function $f \colon D \to \mathbb{C}$, $f(z) = \sum_{k \ge 0} c_k (z - z_0)^k$, is continuous on $D$.

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Radius of convergence of a complex power series](radius-of-convergence.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc for a finite radius.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Existence of the radius of convergence](existence-of-the-radius-of-convergence.md)
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md): applied to the continuous partial sums on a smaller closed disc.

## Sources

- Jiří Lebl, *Basic Analysis II*, v6.3, Proposition 11.3.4 and proof (p. 156): continuity from uniform convergence of the polynomial partial sums on a smaller disc.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Proposition 2.3.4 (p. 44), including the whole-plane case, and Theorem B.1.7 (p. 269), applied to each component.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 7.4.9 (§7.4, p. 113) (not read; unverified).
