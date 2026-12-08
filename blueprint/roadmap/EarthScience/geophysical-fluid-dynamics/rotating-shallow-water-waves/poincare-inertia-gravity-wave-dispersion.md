# Poincare (inertia-gravity) wave dispersion on an f-plane

On an $f$-plane, plane-wave solutions of the linearized rotating shallow-water equations split into a steady geostrophic mode at zero frequency and dispersive Poincare (inertia-gravity) waves whose frequencies have magnitude at least $|f_0|$.

Let $g, H > 0$, $c = \sqrt{gH} > 0$, and $f_0 \in \mathbb{R} \setminus \{0\}$. Substitute a nonzero plane wave with real wavenumbers $(k, l) \in \mathbb{R}^2$ and frequency $\omega \in \mathbb{R}$,

$$
(u, v, \eta)(x, y, t) = (\hat{u}, \hat{v}, \hat{\eta})\,e^{i(kx + ly - \omega t)},
$$

into the linearized $f$-plane [rotating shallow-water equations](f-plane-and-beta-plane-shallow-water-equations.md), and set $K^2 = k^2 + l^2$.

**Dispersion polynomial.** A nontrivial amplitude $(\hat{u}, \hat{v}, \hat{\eta}) \neq 0$ exists if and only if

$$
\omega\bigl(\omega^2 - f_0^2 - c^2 K^2\bigr) = 0.
$$

**Geostrophic mode.** The zero-frequency root $\omega = 0$ corresponds to steady [geostrophic balance](../geostrophic-balance/geostrophic-velocity.md), $(-f_0\hat{v}, f_0\hat{u}) = (-igk\hat{\eta}, -igl\hat{\eta})$, which is horizontally nondivergent ($k\hat{u} + l\hat{v} = 0$).

**Poincare (inertia-gravity) waves.** The nonzero roots satisfy the dispersion relation

$$
\omega = \pm\sqrt{f_0^2 + c^2 K^2}, \qquad |\omega| \ge |f_0|,
$$

with equality $|\omega| = |f_0|$ at $K = 0$ (pure inertial oscillations). For $K > 0$, the phase speed magnitude $|\omega|/K = \sqrt{c^2 + f_0^2/K^2}$ strictly exceeds $c$, whereas the group-velocity vector

$$
\mathbf{c}_g = \nabla_{\mathbf{k}}\omega = \pm\frac{c^2\,(k, l)}{\sqrt{f_0^2 + c^2 K^2}}
$$

has magnitude strictly less than $c$ and approaches $0$ as $K \to 0$.

## Depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [The shallow-water wave speed is positive and squares to g H](../linear-shallow-water-waves/shallow-water-wave-speed.md)
- [Off the equator, geostrophic balance determines the velocity](../geostrophic-balance/geostrophic-velocity.md)

## Proof depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [The shallow-water wave speed is positive and squares to g H](../linear-shallow-water-waves/shallow-water-wave-speed.md)

## Sources

- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 3.8, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), Sections 8.2–8.3, [ScienceDirect](https://www.sciencedirect.com/bookseries/international-geophysics/vol/30).
