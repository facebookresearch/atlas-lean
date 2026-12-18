# Cauchy's integral formula for derivatives

Let $U \subseteq \mathbb{C}$ be [open](../../../../Topology/topological-spaces/topological-space.md), let $f : U \to \mathbb{C}$ be [holomorphic](../cauchy-riemann-equations/holomorphic-function.md), and let $\overline{\Delta_r(p)} \subseteq U$ be a closed disc about $p$ of radius $r$. Then for every $z \in \Delta_r(p)$ and every integer $k \ge 0$ (with $f^{(0)} = f$ and $f^{(k)}$ the $k$-th [complex derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) for $k \ge 1$), with the circle $\partial \Delta_r(p)$ run once counterclockwise as $\zeta(t) = p + r e^{it}$, $0 \le t \le 2\pi$:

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
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)

## Expansion

- Prove that, for each $k\ge0$, the complex derivative of $z\mapsto\int_{\partial\Delta_r(p)}\frac{f(\zeta)}{(\zeta-z)^{k+1}}\,d\zeta$ on $\Delta_r(p)$ may be taken under the integral sign: write the integral as $\int_0^{2\pi}\frac{f(\zeta(t))\,\zeta'(t)}{(\zeta(t)-z)^{k+1}}\,dt$, whose integrand is jointly $C^1$ in $(z,t)$ on $\Delta_r(p)\times[0,2\pi]$, and apply the [parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md).

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Theorem 3.3.4 (§3.3, pp. 74–75), stated for $k \in \mathbb{N} = \{1, 2, 3, \ldots\}$ (p. 8); the case $k = 0$ is Theorem 3.2.15 (p. 69).
