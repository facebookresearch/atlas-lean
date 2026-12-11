# Complex derivative at a point

Let $G \subseteq \mathbb{C}$, let $f : G \to \mathbb{C}$ and let $z_0$ be an interior point of $G$, so that some open disk centred at $z_0$ lies in $G$. The function $f$ is *differentiable* at $z_0$ when the difference quotient $\frac{f(z) - f(z_0)}{z - z_0}$ has a limit as $z \to z_0$; this limit is the *derivative* of $f$ at $z_0$, written $f'(z_0)$. Explicitly, $f'(z_0) = w$ means: for every $\varepsilon > 0$ there is $\delta > 0$ such that

$$\left| \frac{f(z) - f(z_0)}{z - z_0} - w \right| < \varepsilon \quad \text{for all } z \in G \text{ with } 0 < |z - z_0| < \delta.$$

## Expansion

Statement prerequisites:

- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Related topics

- [Complex conjugation is nowhere complex-differentiable](not-differentiable-at-conj.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Definition 2.2.1, §2.2, p. 26, with the limit of Definition 2.1.2, §2.1, p. 22.
