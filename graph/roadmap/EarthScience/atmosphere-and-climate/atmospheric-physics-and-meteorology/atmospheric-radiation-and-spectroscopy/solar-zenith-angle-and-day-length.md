# Solar zenith angle and astronomical day length

**Theorem.** At latitude $\varphi$, declination $\delta$ and hour angle $h$, the solar zenith angle satisfies $\cos\theta_0 = \sin\varphi\sin\delta + \cos\varphi\cos\delta\cos h$; away from the poles the Sun is up for $|h| < h_0$ with $h_0 = \arccos(-\tan\varphi\tan\delta)$ when $|\tan\varphi\tan\delta| < 1$, with explicit polar-night and polar-day cases.

Model the Earth as a sphere and the Sun as a point at infinite distance; ignore refraction and the finite solar disk, and hold $\delta$ fixed over the day. Let $\varphi \in [-\pi/2, \pi/2]$ be the latitude, $\delta \in (-\pi/2, \pi/2)$ the declination (the latitude of the subsolar point) and $h \in (-\pi, \pi]$ the hour angle, the observer's longitude minus that of the subsolar point, with $h = 0$ at local solar noon.

**Zenith angle.** In Earth-fixed Cartesian coordinates the local vertical is $(\cos\varphi\cos\lambda, \cos\varphi\sin\lambda, \sin\varphi)$ and the solar direction is $(\cos\delta\cos\lambda_s, \cos\delta\sin\lambda_s, \sin\delta)$, with $h = \lambda - \lambda_s$. Their dot product is

$$
\cos\theta_0 = \sin\varphi\sin\delta + \cos\varphi\cos\delta\cos h .
$$

**Daylight set.** Suppose $|\varphi| < \pi/2$ and set $x = -\tan\varphi\tan\delta$. Since $\sin\varphi\sin\delta = -x\cos\varphi\cos\delta$, $\cos\theta_0 = \cos\varphi\cos\delta\,(\cos h - x)$ with $\cos\varphi\cos\delta > 0$, so the Sun is above the horizon exactly when $\cos h > x$. On $(-\pi, \pi]$ the daylight set $D = \{h : \cos\theta_0 > 0\}$ is

- empty if $x \ge 1$ (polar night);
- $(-\arccos x, \arccos x)$ if $-1 < x < 1$;
- $(-\pi, \pi)$ if $x = -1$, the Sun touching the horizon at $h = \pi$;
- all of $(-\pi, \pi]$ if $x < -1$ (polar day).

With half-day hour angle $h_0 = |D|/2 \in [0, \pi]$, equal to $0$, $\arccos x$ or $\pi$ in these cases, and the Earth rotating uniformly through $2\pi$ in a solar day of $24\ \mathrm{h}$, the daylight duration is $24\ \mathrm{h} \times h_0/\pi$. At the poles $\varphi = \pm\pi/2$, $\cos\theta_0 = \pm\sin\delta$ is constant: continuous day when $\varphi\delta > 0$, continuous night when $\varphi\delta < 0$, and the Sun on the horizon all day when $\delta = 0$.

At the equinoxes ($\delta = 0$) $x = 0$, so every non-polar latitude has $h_0 = \pi/2$, a $12\ \mathrm{h}$ day.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. L. Hartmann, Global Physical Climatology, 2nd ed., Elsevier (2016), Section 2.7, Eqs. (2.15)–(2.16), [DOI:10.1016/B978-0-12-328531-7.00002-5](https://doi.org/10.1016/B978-0-12-328531-7.00002-5)
- K. N. Liou, An Introduction to Atmospheric Radiation, 2nd ed., Academic Press (2002), Section 2.2, [DOI:10.1016/S0074-6142(02)X8015-2](https://doi.org/10.1016/S0074-6142%2802%29X8015-2)
