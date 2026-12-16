# Power series expansion up to the distance to the boundary

Let $G \subseteq \mathbb{C}$ be a region (a connected open set), let $f : G \to \mathbb{C}$ be holomorphic (complex-differentiable at every point of $G$), and let $z_0 \in G$. Let $d$ be the distance from $z_0$ to the boundary $\partial G$ of $G$: the greatest lower bound of $\{|z - z_0| : z \in \partial G\}$, with $d = \infty$ when $\partial G$ is empty. Then $f$ can be expanded into a power series centred at $z_0$ whose radius of convergence is at least $d$: there are $c_0, c_1, c_2, \ldots \in \mathbb{C}$ such that the radius of convergence of $\sum_{k \ge 0} c_k (z - z_0)^k$ is at least $d$ and

$$
f(z) = \sum_{k \ge 0} c_k (z - z_0)^k \qquad \text{for every } z \text{ with } |z - z_0| < d .
$$

Here the radius of convergence of $\sum_{k \ge 0} c_k (z - z_0)^k$ is the number $R$, either $\infty$ or a real number $R \ge 0$, such that the series converges absolutely when $|z - z_0| < R$ and diverges when $|z - z_0| > R$.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of the subspace $G$.
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md): the infimum formula, for a nonempty boundary only.

## Expansion

Attach the open-disc power series representation and the radius of convergence (Lebl, Theorem 3.3.1, pp. 71–72, and Proposition 2.3.2 with (2.4), p. 42).

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Theorem 3.3.1 and the paragraph before Figure 3.8 (pp. 71–72): one series on the largest centred open disc, hence on every finite centred disc when the domain is the plane. Proposition 2.3.2 and (2.4) (p. 42) characterize its radius. For the boundary and its distance see Definition A.2.22 (p. 244), Proposition A.5.5(ii) (p. 259, nonempty set), and the distance formula in the proof of Theorem 8.2.7 (p. 205).
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 8.1.10 and Definition 8.1.9 (§8.1, p. 124); Theorem 8.1.8 (§8.1, p. 123); Theorem 7.4.3 and Definition 7.4.4 (§7.4, p. 111); Definition 1.4.5 (§1.4, p. 13).

## Related topics

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](differentiable-on-has-f-power-series-on-ball.md)
- [The Taylor series of a holomorphic map converges to it](../../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md)
