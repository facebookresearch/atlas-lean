# Rotating shallow-water equations on the f-plane and beta-plane

The rotating shallow-water equations model a single homogeneous hydrostatic fluid layer of depth $h(x, y, t) = H + \eta(x, y, t) > 0$ on a local tangent plane with Coriolis parameter $f(y)$, generalizing the nonrotating shallow-water system by adding the horizontal Coriolis acceleration.

Let $g > 0$ be gravitational acceleration, let $H > 0$ be the undisturbed layer thickness, and let $f(y) = f_0 + \beta y$ be the Coriolis parameter ($f_0, \beta \in \mathbb{R}$; the **$f$-plane** sets $\beta = 0$, while the **$\beta$-plane** keeps linear variation $\beta \neq 0$, derived from the horizontal projection of the [rotating-frame Coriolis acceleration](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)).

For horizontal velocity $(u, v)$ and layer depth $h > 0$, the **inviscid rotating shallow-water equations** over a flat bottom are

$$
\frac{Du}{Dt} - f(y) v = -g\frac{\partial h}{\partial x}, \qquad \frac{Dv}{Dt} + f(y) u = -g\frac{\partial h}{\partial y}, \qquad \frac{\partial h}{\partial t} + \frac{\partial(h u)}{\partial x} + \frac{\partial(h v)}{\partial y} = 0,
$$

where $D/Dt = \partial_t + u\partial_x + v\partial_y$. Linearizing about a state of rest ($u = v = 0$, $h = H + \eta$ with $|\eta| \ll H$) yields the **linearized rotating shallow-water equations**

$$
\frac{\partial u}{\partial t} - f(y) v = -g\frac{\partial\eta}{\partial x}, \qquad \frac{\partial v}{\partial t} + f(y) u = -g\frac{\partial\eta}{\partial y}, \qquad \frac{\partial\eta}{\partial t} + H\left(\frac{\partial u}{\partial x} + \frac{\partial v}{\partial y}\right) = 0,
$$

reducing to the [nonrotating linear shallow-water system](../linear-shallow-water-waves/shallow-water-wave-eq.md) when $f \equiv 0$, with gravity-wave speed $c = \sqrt{gH} > 0$ and, for $f_0 \neq 0$, **external Rossby radius of deformation** $L_d = c/|f_0| = \sqrt{gH}/|f_0|$.

## Depends on

- [Linear shallow-water equations imply the wave equation](../linear-shallow-water-waves/shallow-water-wave-eq.md)
- [The shallow-water wave speed is positive and squares to g H](../linear-shallow-water-waves/shallow-water-wave-speed.md)
- [Algebraic decomposition of the acceleration in a rotating frame](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)

## Proof depends on

None.

## Sources

- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 3.1 and Section 3.8, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 3.3, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
