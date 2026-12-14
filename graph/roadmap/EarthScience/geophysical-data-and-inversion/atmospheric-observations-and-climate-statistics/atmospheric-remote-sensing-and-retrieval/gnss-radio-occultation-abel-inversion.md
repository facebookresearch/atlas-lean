# GNSS radio occultation Bouguer refraction and Abel transform inversion

For a ray crossing a spherically symmetric atmosphere from infinity to infinity, with refractional radius $x = n(r)\,r$ increasing in $r$, the bending angle $\alpha(a) = -2a\int_a^\infty \frac{d\ln n/dx}{\sqrt{x^2 - a^2}}\,dx$ at impact parameter $a$ inverts exactly: $\ln n(x_0) = \frac{1}{\pi}\int_{x_0}^\infty \frac{\alpha(a)}{\sqrt{a^2 - x_0^2}}\,da$.

**Setting.** Geometric optics in a spherically symmetric medium with refractive index $n(r) > 0$ depending only on the distance $r$ from the center of curvature, for $r \ge r_{\min} > 0$. Assume:

- $n$ is continuously differentiable and the refractional radius $x(r) = n(r)\,r$ is strictly increasing with $x(r) \to \infty$ as $r \to \infty$ (no ducting or super-refraction), so $\ln n$ can be regarded as a function of $x$ on $[x_{\min}, \infty)$;
- $n(r) \to 1$ as $r \to \infty$, and $g(x) = d\ln n/dx$ is continuous and absolutely integrable on $[x_{\min}, \infty)$;
- each ray follows a single path (no multipath), entering from and leaving to infinity, so that both legs traverse the whole refracting atmosphere above the tangent point. (With transmitter and receiver at finite distance this requires both to lie beyond every refracting layer, with $a$ strictly below both endpoint refractional radii; otherwise each leg ends at its own endpoint and the integral to infinity is not the measured angle.)

**Bouguer's rule.** Along any ray, $n(r)\,r\,\sin\psi = a$ is constant, where $\psi$ is the angle between the ray and the radial direction; $a$ is the impact parameter, and at the tangent point $x = a$.

**Theorem.**

**1. Bending angle.** For every $a > x_{\min}$ the total bending angle of the ray with impact parameter $a$ is the finite integral

$$
\alpha(a) = -2a \int_a^\infty \frac{g(x)}{\sqrt{x^2 - a^2}}\,dx .
$$

**2. Abel inversion.** For every $x_0 > x_{\min}$ the refractive index at the tangent level is recovered by

$$
\ln n(x_0) = \frac{1}{\pi} \int_{x_0}^\infty \frac{\alpha(a)}{\sqrt{a^2 - x_0^2}}\,da ,
$$

with the corresponding radius $r_0 = x_0 / n(x_0)$.

**3. Sign.** If $g \le 0$ on $[a, \infty)$ and $g < 0$ on a subset of positive measure, then $\alpha(a) > 0$ (bending toward the planet). The converse fails for a single ray: $\alpha(a) > 0$ is compatible with $g > 0$ on part of the path when a larger weighted negative contribution lies above it.

**Proof of the inversion.** Substitute the bending integral and exchange the order of integration over the region $x_0 \le a \le x$:

$$
\frac{1}{\pi} \int_{x_0}^\infty \frac{\alpha(a)\,da}{\sqrt{a^2 - x_0^2}} = -\frac{2}{\pi} \int_{x_0}^\infty g(x) \int_{x_0}^{x} \frac{a\,da}{\sqrt{x^2 - a^2}\,\sqrt{a^2 - x_0^2}}\,dx .
$$

With $u = a^2$ the inner integral is $\tfrac12 \int_{x_0^2}^{x^2} du/\sqrt{(x^2 - u)(u - x_0^2)} = \pi/2$ for every $x > x_0$. The right side becomes $-\int_{x_0}^\infty g(x)\,dx = \ln n(x_0) - \lim_{x \to \infty} \ln n = \ln n(x_0)$. The exchange is justified by Tonelli's theorem: the same computation with $|g|$ gives $\tfrac{\pi}{2}\int_{x_0}^\infty |g|\,dx < \infty$. Item 3 holds because the weight $2a/\sqrt{x^2 - a^2}$ is positive on $(a, \infty)$.

**Boundary cases.** At the lower limits the integrands have integrable inverse-square-root singularities. In practice the upper limit is truncated and $\alpha(a)$ above the measured top is supplied by a climatology, and $\alpha(a)$ itself is derived from the Doppler shift of the received GNSS carrier; both steps lie outside this statement.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. A. Phinney and D. L. Anderson, On the radio occultation method for studying planetary atmospheres, J. Geophys. Res. 73 (1968), 1819–1827, [DOI:10.1029/JA073i005p01819](https://doi.org/10.1029/JA073i005p01819)
- E. R. Kursinski, G. A. Hajj, J. T. Schofield, R. P. Linfield, and K. R. Hardy, Observing Earth's atmosphere with radio occultation measurements using the Global Positioning System, J. Geophys. Res. 102 (1997), 23429–23465, [DOI:10.1029/97JD01569](https://doi.org/10.1029/97JD01569)
