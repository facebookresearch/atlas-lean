# Gill's steady tropical response to equatorially symmetric heating

Gill (1980) states that in the damped steady long-wave equatorial beta-plane shallow-water model driven by equatorially symmetric localized heating that is Gaussian in latitude, nonnegative and not identically zero, the bounded response separates into an eastward-decaying Kelvin wave and a westward-decaying planetary Rossby wave with off-equatorial low-pressure gyres.

Work in dimensionless equatorial beta-plane units (length scale $(c/(2\beta))^{1/2}$, velocity scale $c$) with equal Rayleigh friction and Newtonian cooling rate $\varepsilon > 0$. The steady long-wave system below for horizontal velocity $(u, v)$ and geopotential perturbation $p$ on $\mathbb{R}^2$, driven by heating $Q(x, y)$, uses the long-wave approximation of Gill (1980, Section 2, eq. (2.12), p. 450), in which $\varepsilon v$ is neglected in the meridional momentum balance so that the zonal flow is geostrophic:

$$
\varepsilon u - \frac{1}{2}y v = -\partial_x p, \qquad \frac{1}{2}y u = -\partial_y p, \qquad \varepsilon p + \partial_x u + \partial_y v = -Q.
$$

Let the heating be equatorially symmetric with Gaussian meridional profile $Q(x, y) = F(x)\,e^{-y^2/4}$, where $F$ is continuous and vanishes outside $[-L, L]$ for some $L > 0$. Define

$$
q_0(x) = -\int_{-\infty}^x e^{-\varepsilon(x - s)} F(s)\,ds, \qquad q_2(x) = -\int_x^\infty e^{-3\varepsilon(s - x)} F(s)\,ds,
$$

and

$$
\begin{aligned}
p(x, y) &= \frac{1}{2}\Big(q_0(x) + q_2(x)(1 + y^2)\Big)e^{-y^2/4}, \\
u(x, y) &= \frac{1}{2}\Big(q_0(x) + q_2(x)(y^2 - 3)\Big)e^{-y^2/4}, \\
v(x, y) &= \Big(F(x) + 4\varepsilon\,q_2(x)\Big)\,y\,e^{-y^2/4}.
\end{aligned}
$$

Gill (1980, Section 2, eqs. (2.6), (2.8) and (2.11), p. 450, and Sections 3–4, eqs. (3.1)–(4.5), pp. 451–455) states that:

1. $(u, v, p)$ solves the system at every point of $\mathbb{R}^2$, $u$, $v$ and $p$ are bounded on $\mathbb{R}^2$, and for every $y$ they tend to $0$ as $|x| \to \infty$;
2. every jointly $C^1$ solution of the system on $\mathbb{R}^2$ that is bounded and tends to $0$ as $|x| \to \infty$ for every $y$ equals $(u, v, p)$;
3. $\varepsilon q_0 + q_0' = -F$ and $3\varepsilon q_2 - q_2' = -F$ on $\mathbb{R}$;
4. for $x > L$, $q_2(x) = 0$ and $q_0(x) = q_0(L)\,e^{-\varepsilon(x - L)}$ (the Kelvin component decays eastward), and for $x < -L$, $q_0(x) = 0$ and $q_2(x) = q_2(-L)\,e^{3\varepsilon(x + L)}$ (the long-Rossby component decays westward, three times faster);
5. if $F \ge 0$ and $F \not\equiv 0$, then $u(x, 0) < 0$ for every $x > L$ and $u(x, 0) > 0$ for every $x < -L$.

## Remarks

- Gill (1980, Sections 3–4, pp. 451–455) states further that the vertical velocity is $w = \varepsilon p + Q$, and that when $F \ge 0$ and $F \not\equiv 0$, west of the forcing the geopotential $p(x, y) = \frac{1}{2}q_2(x)(1 + y^2)e^{-y^2/4}$ attains its off-equatorial minima at $y = \pm\sqrt{3}$ (the low-pressure gyres).
- Matsuno (1966, Section 3), Gill (1982, Section 11.12) and Vallis (2017, Section 8.4) state that $q_0$ and $q_2$ are the amplitudes of the Kelvin mode and of the lowest symmetric long Rossby mode of the equatorial wave spectrum.

## Depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Proof depends on

- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Sources

- A. E. Gill, *Some simple solutions for heat-induced tropical circulation*, Q. J. R. Meteorol. Soc. 106(449) (1980), 447–462, [DOI:10.1256/smsqj.44904](https://doi.org/10.1256/smsqj.44904), Section 2, eq. (2.12), p. 450.
- A. E. Gill, *Some simple solutions for heat-induced tropical circulation*, Q. J. R. Meteorol. Soc. 106(449) (1980), 447–462, [DOI:10.1256/smsqj.44904](https://doi.org/10.1256/smsqj.44904), Section 2, eqs. (2.6), (2.8) and (2.11), p. 450, and Sections 3–4, eqs. (3.1)–(4.5), pp. 451–455 (not read; unverified).
- T. Matsuno, *Quasi-geostrophic motions in the equatorial area*, J. Meteorol. Soc. Jpn. 44(1) (1966), 25–43, [DOI:10.2151/jmsj1965.44.1_25](https://doi.org/10.2151/jmsj1965.44.1_25), Section 3 (not read; unverified).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), [ScienceDirect](https://www.sciencedirect.com/bookseries/international-geophysics/vol/30), Section 11.12 (not read; unverified).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417), Section 8.4 (not read; unverified).
