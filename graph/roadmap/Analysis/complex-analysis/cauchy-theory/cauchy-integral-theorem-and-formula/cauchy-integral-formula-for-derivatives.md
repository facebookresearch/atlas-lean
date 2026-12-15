# Cauchy's integral formula for derivatives

Let $U \subseteq \mathbb{C}$ be [open](../../../../Topology/topological-spaces/topological-space.md), let $f : U \to \mathbb{C}$ be [holomorphic](../cauchy-riemann-equations/holomorphic-function.md), and let $\overline{\Delta_r(p)} \subseteq U$ be a closed disc about $p$ of radius $r$. Then for every $z \in \Delta_r(p)$ and every $k \in \mathbb{N}$ (with $f^{(0)} = f$ and $f^{(k)}$ the $k$-th [complex derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) for $k \ge 1$):

$$
f^{(k)}(z) = \frac{k!}{2\pi i} \int_{\partial \Delta_r(p)} \frac{f(\zeta)}{(\zeta - z)^{k+1}} \, d\zeta.
$$

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Holomorphic functions are infinitely differentiable](holomorphic-is-infinitely-differentiable.md)
- [Cauchy's integral formula for a circle](cauchy-integral-formula-for-a-circle.md)

## Expansion

Prove that the $x$ and $y$ partial derivatives pass under the integral, by the Leibniz integral rule and its several-variable generalization (Lebl cites it in the proof of Theorem 3.3.4, §3.3, pp. 74–75).

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Theorem 3.3.4 (§3.3, pp. 74–75).
