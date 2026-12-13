# Gill's steady tropical response to equatorially symmetric heating

In the damped steady long-wave equatorial beta-plane shallow-water model driven by equatorially symmetric localized heating, the bounded response separates into an eastward-decaying Kelvin wave and a westward-decaying planetary Rossby wave with off-equatorial low-pressure gyres.

In dimensionless equatorial beta-plane units (length scale $(c/(2\beta))^{1/2}$, velocity scale $c$) with equal Rayleigh friction and Newtonian cooling rate $\varepsilon > 0$, consider the steady long-wave (low-frequency) linearized shallow-water equations for horizontal velocity $(u, v)$ and geopotential perturbation $p$ on $\mathbb{R}^2$ driven by heating $Q(x, y)$ (where $\varepsilon v$ is neglected in the meridional momentum balance so zonal flow is geostrophic):

$$
\varepsilon u - \frac{1}{2}y v = -\partial_x p, \qquad \frac{1}{2}y u = -\partial_y p, \qquad \varepsilon p + \partial_x u + \partial_y v = -Q.
$$

Suppose the heating is equatorially symmetric with Gaussian meridional profile $Q(x, y) = F(x)\,e^{-y^2/4}$, where $F \in C_c^0(\mathbb{R})$ is continuous and compactly supported. Define the bounded functions $q_0$ and $q_2$ on $\mathbb{R}$ as the bounded solutions of

$$
\varepsilon q_0 + q_0' = -F, \qquad \varepsilon q_2 - \frac{1}{3}q_2' = -\frac{1}{3}F,
$$

namely

$$
q_0(x) = -\int_{-\infty}^x e^{-\varepsilon(x - s)} F(s)\,ds, \qquad q_2(x) = -\int_x^\infty e^{-3\varepsilon(s - x)} F(s)\,ds.
$$

Then a bounded solution $(u, v, p)$ on $\mathbb{R}^2$ decaying as $|x|, |y| \to \infty$ is given explicitly by

$$
\begin{aligned}
p(x, y) &= \frac{1}{2}\Big(q_0(x) + q_2(x)(1 + y^2)\Big)e^{-y^2/4}, \\
u(x, y) &= \frac{1}{2}\Big(q_0(x) + q_2(x)(y^2 - 3)\Big)e^{-y^2/4}, \\
v(x, y) &= \Big(F(x) + 4\varepsilon\,q_2(x)\Big)\,y\,e^{-y^2/4},
\end{aligned}
$$

with vertical velocity $w = \varepsilon p + Q$. The Kelvin component ($q_0$) is nonzero only east of the western edge of $\operatorname{supp} F$ and decays eastward like $e^{-\varepsilon x}$, whereas the long-Rossby component ($q_2$) is nonzero only west of the eastern edge of $\operatorname{supp} F$ and decays westward like $e^{3\varepsilon x}$ (three times faster). When $F \ge 0$ and $F \not\equiv 0$, $q_0 \le 0$ and $q_2 \le 0$ everywhere; east of $\operatorname{supp} F$, $u = \frac{1}{2}q_0 e^{-y^2/4} < 0$; west of $\operatorname{supp} F$, $u(x, 0) = -\frac{3}{2}q_2(x) > 0$ on the equator and $p(x, y) = \frac{1}{2}q_2(x)(1 + y^2)e^{-y^2/4}$ attains its off-equatorial minima at $y = \pm\sqrt{3}$.

## Depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Proof depends on

- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Sources

- A. E. Gill, *Some simple solutions for heat-induced tropical circulation*, Q. J. R. Meteorol. Soc. 106(449) (1980), 447–462, Section 2, eqs. (2.6), (2.8), (2.11)–(2.12), p. 450 (long-wave approximation), and Sections 3–4, eqs. (3.1)–(4.5), pp. 451–455, [DOI:10.1256/smsqj.44904](https://doi.org/10.1256/smsqj.44904).
- T. Matsuno, *Quasi-geostrophic motions in the equatorial area*, J. Meteorol. Soc. Jpn. 44(1) (1966), 25–43, Section 3, [DOI:10.2151/jmsj1965.44.1_25](https://doi.org/10.2151/jmsj1965.44.1_25).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), Section 11.12, [ScienceDirect](https://www.sciencedirect.com/bookseries/international-geophysics/vol/30).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 8.4, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
