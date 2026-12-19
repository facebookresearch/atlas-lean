# Daily-mean top-of-atmosphere solar insolation

**Theorem.** With the Sun–Earth distance and declination fixed over a day, the daily-mean top-of-atmosphere insolation at latitude $\varphi$ is $\bar{Q} = (S_0/\pi)(a/r)^2\,(h_0\sin\varphi\sin\delta + \cos\varphi\cos\delta\sin h_0)$, where $h_0$ is the half-day hour angle.

Let $S_0 > 0$ be the solar constant, the irradiance normal to the beam at the mean Sun–Earth distance $a > 0$, and let $r > 0$ be the actual distance, held constant over the day along with the declination $\delta \in (-\pi/2, \pi/2)$. At latitude $\varphi \in (-\pi/2, \pi/2)$ and hour angle $h$, the instantaneous insolation on a horizontal surface at the top of the atmosphere is

$$
Q(h) = S_0 \left(\frac{a}{r}\right)^2 \max\bigl(\cos\theta_0(h), 0\bigr),
$$

with $\cos\theta_0$ and $h_0 \in [0, \pi]$ from the [solar zenith angle and day length](solar-zenith-angle-and-day-length.md), so $\cos\theta_0 > 0$ on $(-h_0, h_0)$ up to at most one point.

**Statement.** Averaging uniformly in $h$ over one rotation,

$$
\bar{Q} = \frac{1}{2\pi}\int_{-\pi}^{\pi} Q(h)\,dh = \frac{S_0}{\pi}\left(\frac{a}{r}\right)^2 \bigl(h_0 \sin\varphi\sin\delta + \cos\varphi\cos\delta\sin h_0\bigr).
$$

In polar night ($h_0 = 0$) $\bar{Q} = 0$; in polar day ($h_0 = \pi$) $\bar{Q} = S_0 (a/r)^2 \sin\varphi\sin\delta$; at an equinox ($\delta = 0$, $h_0 = \pi/2$) $\bar{Q} = (S_0/\pi)(a/r)^2\cos\varphi$. At the poles $\varphi = \pm\pi/2$, where $\cos\theta_0 = \pm\sin\delta$ is constant, $\bar{Q} = S_0 (a/r)^2 \max(\pm\sin\delta, 0)$, which vanishes at an equinox.

**Proof.** The integrand vanishes outside $(-h_0, h_0)$ up to a null set, and $\int_{-h_0}^{h_0} (\sin\varphi\sin\delta + \cos\varphi\cos\delta\cos h)\,dh = 2h_0\sin\varphi\sin\delta + 2\cos\varphi\cos\delta\sin h_0$.

As a check, averaging the equinox value over the sphere with area weight $\tfrac12\cos\varphi\,d\varphi$ at $r = a$ gives $(S_0/\pi)\cdot\tfrac12\int_{-\pi/2}^{\pi/2}\cos^2\varphi\,d\varphi = S_0/4$, the [global mean solar input](../../global-mean-solar-input/global-mean-solar-input-eq.md).

## Depends on

- [Global mean solar input is a quarter of the solar constant](../../global-mean-solar-input/global-mean-solar-input-eq.md)
- [Solar zenith angle and astronomical day length](solar-zenith-angle-and-day-length.md)

## Proof depends on

- [Solar zenith angle and astronomical day length](solar-zenith-angle-and-day-length.md)

## Sources

- D. L. Hartmann, Global Physical Climatology, 2nd ed., Elsevier (2016), Section 2.7, Eq. (2.17), [DOI:10.1016/B978-0-12-328531-7.00002-5](https://doi.org/10.1016/B978-0-12-328531-7.00002-5)
