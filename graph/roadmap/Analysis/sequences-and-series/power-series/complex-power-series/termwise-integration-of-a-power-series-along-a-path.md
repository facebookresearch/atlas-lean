# Termwise integration of a power series along a path

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$ whose radius of convergence $R$ satisfies $R > 0$ (possibly $R = \infty$), and let $D = \{z \in \mathbb{C} : |z - z_0| < R\}$. Let $\gamma \colon [a, b] \to \mathbb{C}$ be a piecewise smooth path whose image lies in $D$: $\gamma$ is continuous, and there are $a = t_0 < t_1 < \dots < t_m = b$ such that on each open piece $(t_{j-1}, t_j)$ it has a continuous nonzero derivative with finite one-sided limits at the endpoints. For $g$ continuous on the image of $\gamma$, write $\int_\gamma g(z)\,dz = \sum_{j=1}^{m} \int_{t_{j-1}}^{t_j} g(\gamma(t))\,(\gamma|_{[t_{j-1},t_j]})'(t)\,dt$. Then the series of integrals $\sum_{k \ge 0} \int_\gamma c_k (z - z_0)^k\,dz$ converges, and

$$
\int_\gamma \sum_{k \ge 0} c_k (z - z_0)^k \, dz = \sum_{k \ge 0} \int_\gamma c_k (z - z_0)^k \, dz .
$$

In particular, if $\gamma$ is closed, that is $\gamma(a) = \gamma(b)$, then $\int_\gamma \sum_{k \ge 0} c_k (z - z_0)^k \, dz = 0$.

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Radius of convergence of a complex power series](radius-of-convergence.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc for a finite radius.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): after rescaling the parameter interval, with equal endpoints in the closed case.

## Proof depends on

- [Existence of the radius of convergence](existence-of-the-radius-of-convergence.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the maximum distance from the centre along the path (Theorem A.0.1).

## Expansion

Attach the interchange of uniform limits and path integrals (Beck et al., Proposition 7.3.6, pp. 109–110) and the vanishing of closed-path integrals of the monomials $(z - z_0)^k$ cited from Exercise 4.5.15, p. 77, used in the proof of Corollary 7.4.10.

## Sources

- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 7.4.10 (§7.4, p. 114); piecewise smooth paths and integrals along them as in Definition 1.4.11 (§1.4, pp. 13–14) and Definition 4.1.1 (§4.1, pp. 60–61), with the endpoint footnotes on pp. 14 and 61, <https://matthbeck.github.io/papers/complex.pdf>.
