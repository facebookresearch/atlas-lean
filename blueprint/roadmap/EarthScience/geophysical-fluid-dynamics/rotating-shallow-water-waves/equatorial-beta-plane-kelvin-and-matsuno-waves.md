# Matsuno equatorial wave spectrum and the equatorial Kelvin wave

On the equatorial $\beta$-plane ($f = \beta y$), meridional trapping of linearized shallow-water waves yields a discrete Hermite-function spectrum comprising eastward equatorial Kelvin waves, Yanai mixed Rossby–gravity waves, equatorial Poincare waves, and westward equatorial Rossby waves.

Let $g, H, \beta > 0$, set $c = \sqrt{gH} > 0$, and define the equatorial Rossby deformation radius $L_{\mathrm{eq}} = \sqrt{c/\beta} > 0$. Consider zonally harmonic solutions ($k \in \mathbb{R}$, $\omega \in \mathbb{R} \setminus \{0\}$) decaying as $|y| \to \infty$,

$$
(u, v, \eta)(x, y, t) = \bigl(\hat{u}(y), \hat{v}(y), \hat{\eta}(y)\bigr)\,e^{i(kx - \omega t)},
$$

of the linearized [rotating shallow-water equations](f-plane-and-beta-plane-shallow-water-equations.md) with $f(y) = \beta y$.

**Meridional modes ($v \not\equiv 0$).** Eliminating $\hat{u}$ and $\hat{\eta}$ (for $\omega^2 \neq c^2 k^2$) yields the harmonic-oscillator equation for $\hat{v}(y)$,

$$
\frac{d^2\hat{v}}{dy^2} + \left(\frac{\omega^2}{c^2} - k^2 - \frac{\beta k}{\omega} - \frac{\beta^2 y^2}{c^2}\right)\hat{v} = 0.
$$

Square-integrable solutions on $\mathbb{R}$ exist if and only if $\hat{v}(y)$ is a nonzero scalar multiple of $H_n(y/L_{\mathrm{eq}}) \exp(-y^2/(2L_{\mathrm{eq}}^2))$ for a nonnegative integer $n \in \mathbb{N}$ (where $H_n(\xi) = (-1)^n e^{\xi^2} \frac{d^n}{d\xi^n} e^{-\xi^2}$ is the $n$-th physicists' Hermite polynomial) and $\omega$ solves **Matsuno's dispersion relation**:

$$
\frac{\omega^2}{c^2} - k^2 - \frac{\beta k}{\omega} = \frac{(2n + 1)\beta}{c}.
$$

For each $n \ge 1$ and $k \neq 0$, this cubic has three distinct nonzero real roots: two high-frequency equatorial inertia-gravity modes and one low-frequency westward equatorial Rossby mode (generalizing midlatitude [Rossby waves](../rossby-waves/rossby-dispersion-iff.md)); at $k = 0$, the Rossby branch reaches $\omega = 0$. For $n = 0$, the factor $(\omega + ck)(\omega^2 - c k \omega - \beta c) = 0$ has spurious root $\omega = -ck$ (which yields unbounded $\hat{u}, \hat{\eta}$), leaving the **Yanai (mixed Rossby–gravity) wave** $\omega^2 - c k \omega - \beta c = 0$.

**Equatorial Kelvin wave ($v \equiv 0$).** Setting $\hat{v} \equiv 0$ gives $\omega^2 = c^2 k^2$ and $\hat{\eta}'(y) = -(\beta k / \omega) y \hat{\eta}(y)$. Decay as $|y| \to \infty$ holds if and only if $\omega = +c k$, yielding the strictly eastward, nondispersive **equatorial Kelvin wave**

$$
\omega = c k, \qquad \eta(x, y, t) = \eta_0 \exp\!\left(-\frac{\beta y^2}{2c}\right) e^{i(k x - c k t)}, \qquad u(x, y, t) = \sqrt{\frac{g}{H}}\,\eta(x, y, t).
$$

## Depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Coastal Kelvin wave dispersion and unidirectional trapping](coastal-kelvin-wave-dispersion.md)
- [Solved and product forms of the Rossby dispersion relation agree](../rossby-waves/rossby-dispersion-iff.md)

## Proof depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Coastal Kelvin wave dispersion and unidirectional trapping](coastal-kelvin-wave-dispersion.md)

## Sources

- T. Matsuno, *Quasi-geostrophic motions in the equatorial area*, J. Meteorol. Soc. Jpn. 44(1) (1966), 25–43, Section 3, [DOI:10.2151/jmsj1965.44.1_25](https://doi.org/10.2151/jmsj1965.44.1_25).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 8.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), Sections 11.5–11.6, [ScienceDirect](https://www.sciencedirect.com/bookseries/international-geophysics/vol/30).
