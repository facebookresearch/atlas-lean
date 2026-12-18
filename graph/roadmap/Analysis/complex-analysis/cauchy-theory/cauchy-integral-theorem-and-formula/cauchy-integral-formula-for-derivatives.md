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
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)

## Expansion

- Prove that $f(z)=\frac{1}{2\pi i}\int_{\partial\Delta_r(p)}\frac{f(\zeta)}{\zeta-z}\,d\zeta$ for every $z\in\Delta_r(p)$ (Lebl, 2026, Theorem 3.2.15, §3.2.4, pp. 69–70).
- Prove that, for each $k\ge0$, the complex derivative of $z\mapsto\int_{\partial\Delta_r(p)}\frac{f(\zeta)}{(\zeta-z)^{k+1}}\,d\zeta$ on $\Delta_r(p)$ may be taken under the integral sign: write the integral as $\int_0^{2\pi}\frac{f(\zeta(t))\,\zeta'(t)}{(\zeta(t)-z)^{k+1}}\,dt$, whose integrand is jointly $C^1$ in $(z,t)$ on $\Delta_r(p)\times[0,2\pi]$ (as $f$ is $C^1$ in the real coordinates by [Holomorphic functions are infinitely differentiable](holomorphic-is-infinitely-differentiable.md), applied on an open disc about $p$ inside $U$, and $|\zeta(t)-z|\ge r-|z-p|>0$), and apply the [parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md); the real derivative it gives is multiplication by $\int_0^{2\pi}\frac{(k+1)f(\zeta(t))\,\zeta'(t)}{(\zeta(t)-z)^{k+2}}\,dt$, hence that is the complex derivative (Lebl, 2026, proof of Theorem 3.3.4, §3.3, p. 75, where the partial derivatives in the real coordinates $x,y$ of $z=x+iy$ pass under the integral by the Leibniz integral rule, the integrand's partial derivatives being continuous in $(z,\zeta)$).
- Prove that if the formula holds for some $k\ge0$ at every point of $\Delta_r(p)$, then it holds for $k+1$: differentiate it in $z$, the left side giving $f^{(k+1)}$ and the right side passing under the integral sign by the step above, with $\frac{\partial}{\partial z}(\zeta-z)^{-(k+1)}=(k+1)(\zeta-z)^{-(k+2)}$ (Lebl, 2026, proof of Theorem 3.3.4, §3.3, p. 75).

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Theorem 3.3.4 (§3.3, pp. 74–75), stated for $k \in \mathbb{N} = \{1, 2, 3, \ldots\}$ (p. 8); the case $k = 0$ is Theorem 3.2.15 (p. 69).
