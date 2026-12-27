# Equal-area closure for Hadley cells with off-equatorial heating

In the Lindzen–Hou model the two cells share an ascent latitude, but each cell must balance its own heating and cooling. The latitude of ascent is an unknown, not the prescribed location of peak heating.

Consider a steady, dry, axisymmetric Boussinesq atmosphere with exactly two overturning cells. Let $a,\Omega,g,H,\theta_0>0$ denote planetary radius, rotation rate, gravitational acceleration, constant tropospheric depth and reference potential temperature. Assume hydrostatic and gradient-wind balance with zero surface zonal wind. Potential temperature relaxes towards radiative–convective equilibrium on a single constant Newtonian timescale $\tau>0$ throughout both cells.

Measure latitude $\varphi$ in radians, positive towards the summer pole. For a vertically integrable potential temperature field $\theta(\varphi,z)$ at height $z$ above the surface, use the depth average

$$
\widehat\theta(\varphi)=\frac{1}{H}\int_0^H\theta(\varphi,z)\,dz.
$$

For a fractional temperature contrast parameter $\Delta_h>0$ and a forcing maximum at $0<\varphi_m<\pi/2$, prescribe the depth-averaged equilibrium profile by

$$
\theta_E(\varphi)=\theta_0\left[1+\frac{\Delta_h}{3}\left(1-3(\sin\varphi-\sin\varphi_m)^2\right)\right].
$$

Let $-\pi/2<\varphi_w<0<\varphi_a<\varphi_s<\pi/2$ denote the winter edge, ascent latitude and summer edge. The zonal wind vanishes at $\varphi_a$ throughout the ascending column. Aloft, the air conserves its axial angular momentum from ascent. Use the same depth-averaged potential temperature profile in both cells, with value $\theta_a\in\mathbb R$ at ascent:

$$
\theta_M(\varphi)=\theta_a-\theta_0\frac{\Omega^2a^2}{2gH}
\frac{(\cos^2\varphi_a-\cos^2\varphi)^2}{\cos^2\varphi}.
$$

Outside the cells use $\theta_E$. The **two-cell equal-area closure** for $(\varphi_w,\varphi_a,\varphi_s,\theta_a)$ requires continuity at the two outer edges,

$$
\theta_M(\varphi_w)=\theta_E(\varphi_w),\qquad
\theta_M(\varphi_s)=\theta_E(\varphi_s),
$$

and imposes two energy balances as closure conditions, one for the winter cell, which crosses the equator, and one for the summer cell:

$$
\int_{\varphi_w}^{\varphi_a}(\theta_M-\theta_E)\cos\varphi\,d\varphi=0,\qquad
\int_{\varphi_a}^{\varphi_s}(\theta_M-\theta_E)\cos\varphi\,d\varphi=0.
$$

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Lindzen and Hou report that displacing the heating peak by just $2^\circ$ strengthened the winter circulation substantially while leaving little overturning in summer. They also found a stronger annual mean circulation than they obtained by averaging the heating before computing the circulation (NASA NTRS 19890029360, abstract).

## Sources

- S. A. Hill, S. Bordoni and J. L. Mitchell, *Axisymmetric Constraints on Cross-Equatorial Hadley Cell Extent*, Journal of the Atmospheric Sciences 76 (2019), 1547–1564. [Author version, arXiv:1810.11105v2](https://arxiv.org/abs/1810.11105v2), §§1–2, (1b)–(1e) and (2a)–(2b), pp. 2–3; §3, (6), p. 5; §3b(1), (8)–(9), p. 6; §3c, pp. 7–8, for the closure.
- I. Guendelman and Y. Kaspi, *An Axisymmetric Limit for the Width of the Hadley Cell on Planets With Large Obliquity and Long Seasonality*, Geophysical Research Letters 45 (2018), 13213–13221. [Author version, arXiv:1903.11656v1](https://arxiv.org/abs/1903.11656v1), §2, (5)–(6), p. 5, for the two latitude integrals only. The extra match to equilibrium at ascent in (7) is not part of the closure stated here.
- R. S. Lindzen and A. Y. Hou, *Hadley Circulations for Zonally Averaged Heating Centered off the Equator*, Journal of the Atmospheric Sciences 45 (1988), 2416–2427, [NASA NTRS record 19890029360](https://ntrs.nasa.gov/citations/19890029360), abstract only.
