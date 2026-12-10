# Power series expansion up to the distance to the boundary

Let $G \subseteq \mathbb{C}$ be a region (a connected open set), let $f : G \to \mathbb{C}$ be holomorphic (complex-differentiable at every point of $G$), and let $z_0 \in G$. Let $d$ be the distance from $z_0$ to the boundary $\partial G$ of $G$: the greatest lower bound of $\{|z - z_0| : z \in \partial G\}$, with $d = \infty$ when $\partial G$ is empty. Then $f$ can be expanded into a power series centred at $z_0$ whose radius of convergence is at least $d$: there are $c_0, c_1, c_2, \ldots \in \mathbb{C}$ such that the radius of convergence of $\sum_{k \ge 0} c_k (z - z_0)^k$ is at least $d$ and

$$
f(z) = \sum_{k \ge 0} c_k (z - z_0)^k \qquad \text{for every } z \text{ with } |z - z_0| < d .
$$

Here the radius of convergence of $\sum_{k \ge 0} c_k (z - z_0)^k$ is the number $R$, either $\infty$ or a real number $R \ge 0$, such that the series converges absolutely when $|z - z_0| < R$ and diverges when $|z - z_0| > R$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the subspace $G$.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): the infimum formula, for a nonempty boundary only.

## Expansion

Attach the open-disc power series representation of Beck et al., Theorem 8.1.8 (§8.1, p. 123), and the radius of convergence of §7.4 (Theorem 7.4.3 and Definition 7.4.4, p. 111).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Corollary 8.1.10, §8.1, p. 124, with Definition 8.1.9 (distance to the boundary) on the same page; the expansion is the one of Theorem 8.1.8, §8.1, p. 123. The radius of convergence is Theorem 7.4.3 and Definition 7.4.4, §7.4, p. 111, and the boundary is Definition 1.4.5, §1.4, p. 13.

## Related topics

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](differentiable-on-has-f-power-series-on-ball.md)
- [The Taylor series of a holomorphic map converges to it](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md)
