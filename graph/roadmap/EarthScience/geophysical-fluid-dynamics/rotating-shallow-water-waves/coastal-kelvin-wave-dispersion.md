# Coastal Kelvin wave dispersion and unidirectional trapping

Along a straight vertical coast on an $f$-plane, the linearized rotating shallow-water equations admit a unique bounded wave with vanishing cross-shore velocity: a nondispersive coastal Kelvin wave trapped exponentially within one Rossby deformation radius and propagating with the boundary on its right in the Northern Hemisphere.

Let $g, H > 0$, $c = \sqrt{gH} > 0$, and $f_0 \in \mathbb{R} \setminus \{0\}$, with external deformation radius $L_d = c/|f_0| > 0$. Consider the linearized $f$-plane [rotating shallow-water equations](f-plane-and-beta-plane-shallow-water-equations.md) on the half-plane $y \ge 0$ with an impermeable boundary at $y = 0$ ($v(x, 0, t) = 0$) and boundedness as $y \to +\infty$. Seek nontrivial solutions with identically zero cross-shore flow ($v \equiv 0$) and harmonic alongshore structure ($k \in \mathbb{R} \setminus \{0\}$, $\omega \in \mathbb{R}$):

$$
(u, \eta)(x, y, t) = \bigl(\tilde{u}(y), \tilde{\eta}(y)\bigr)\,e^{i(kx - \omega t)}.
$$

**Alongshore wave relation.** The $x$-momentum and continuity equations reduce to the one-dimensional nonrotating wave system $\partial_t u = -g\partial_x \eta$, $\partial_t \eta = -H\partial_x u$, forcing $\omega^2 = c^2 k^2$ and $\tilde{u}(y) = (g k/\omega)\,\tilde{\eta}(y)$.

**Cross-shore geostrophic decay.** The $y$-momentum equation reduces to cross-shore [geostrophic balance](../geostrophic-balance/geostrophic-velocity.md), $f_0 \tilde{u}(y) = -g \tilde{\eta}'(y)$, which yields $\tilde{\eta}'(y) = -(f_0 k / \omega)\tilde{\eta}(y)$ and hence $\tilde{\eta}(y) = \eta_0 \exp(-(f_0 k / \omega) y)$.

**Unidirectional propagation.** Boundedness as $y \to +\infty$ holds if and only if $f_0 k / \omega > 0$, uniquely selecting the dispersion relation and trapped profile

$$
\omega = \operatorname{sgn}(f_0)\, c\, k, \qquad \eta(x, y, t) = \eta_0 \exp\!\left(-\frac{y}{L_d}\right) e^{i(k x - \omega t)}, \qquad u(x, y, t) = \operatorname{sgn}(f_0)\sqrt{\frac{g}{H}}\,\eta(x, y, t).
$$

Thus the coastal Kelvin wave is nondispersive with phase and group speed $c = \sqrt{gH}$ and travels strictly eastward ($+x$, keeping the boundary $y = 0$ to its right) when $f_0 > 0$, and strictly westward ($-x$, keeping the boundary to its left) when $f_0 < 0$.

## Depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Off the equator, geostrophic balance determines the velocity](../geostrophic-balance/geostrophic-velocity.md)

## Proof depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Off the equator, geostrophic balance determines the velocity](../geostrophic-balance/geostrophic-velocity.md)
- [Linear shallow-water equations imply the wave equation](../linear-shallow-water-waves/shallow-water-wave-eq.md)

## Sources

- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 3.8, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), Section 10.4, [ScienceDirect](https://www.sciencedirect.com/bookseries/international-geophysics/vol/30).
