# Hadley overturning in the absence of eddy stress

In Held's reduced momentum balance, zero eddy stress need not shut down the overturning: the mean flow can instead have zero absolute vorticity.

Consider a steady zonal mean at a fixed pressure above the boundary layer on a planet of radius $a>0$. At latitude $-\pi/2<\varphi<\pi/2$, let $u,v$ be the zonal and meridional wind components. An overbar denotes the longitude average and a prime the departure from it. Let $f$ denote the Coriolis parameter and $\bar\zeta$ the mean vertical component of relative vorticity. Assume the indicated average and latitude derivative exist. The horizontal divergence of eddy momentum flux in the zonal wind budget is

$$
S=\frac{1}{a\cos^2\varphi}\frac{\partial}{\partial\varphi}
\left(\cos^2\varphi\,\overline{u'v'}\right).
$$

Neglect vertical momentum transport by both the eddies and the mean flow, but retain horizontal advection by the mean flow. Suppose the resulting balance holds:

$$
(f+\bar\zeta)\bar v=S.
$$

If $S=0$ at this latitude, then $\bar v=0$ or $f+\bar\zeta=0$ there.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For $|\bar\zeta|\ll |f|$, the reduced balance gives $f\bar v\simeq S$: the eddy flux divergence then controls the meridional flow (Held, lecture 6, pp. 30–31; Schneider, O'Gorman and Levine, §3.4, paragraph 42, (14), pp. 12–13). The velocity $\bar v$ is the Eulerian mean. By contrast, for two quasi-geostrophic layers the [transformed Eulerian mean formulation](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/eliassen-palm-flux-and-non-acceleration-theorem.md) gives $\partial_t\bar u_1=fv_1^*+\overline{v'_1 q'_1}$, where $t$ is time, subscript $1$ denotes the upper layer, $v_1^*$ is its residual meridional velocity and $q_1$ its potential vorticity (Held, lecture 4, (27), p. 21). Held argues that the two circulations nearly coincide on the tropical side of the subtropical jet where eddy transport of layer thickness becomes weak (lecture 6, discussion after (36), p. 30).

## Sources

- I. M. Held and GFD/2000 Fellows, [*The General Circulation of the Atmosphere*](https://gfd.whoi.edu/wp-content/uploads/sites/18/2018/03/lectures2000_21464.pdf), Woods Hole Oceanographic Institution, 2000 proceedings, lecture 1, pp. 4–5; lecture 4, (27)–(28), p. 21; lecture 6, (35)–(37) and the zero-stress case following (37), pp. 30–31.
- T. Schneider, P. A. O'Gorman and X. J. Levine, [*Water vapor and the dynamics of climate changes*](https://pog.mit.edu/src/schneider_water_vapor_dynamics_review_2010.pdf), Reviews of Geophysics 48 (2010), RG3001, §3.2, paragraph 27, (10), pp. 8–9, and §3.4, paragraph 42, (14), pp. 12–13.
