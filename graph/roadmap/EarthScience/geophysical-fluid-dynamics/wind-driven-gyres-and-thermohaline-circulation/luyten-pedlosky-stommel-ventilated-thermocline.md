# Luyten–Pedlosky–Stommel ventilated thermocline model

Luyten, Pedlosky and Stommel (1983) state that in the steady, inviscid, layered planetary-geostrophic thermocline driven by downward Ekman pumping over a subtropical gyre, Sverdrup balance and potential-vorticity conservation determine the layer depths in closed form on ventilated streamlines and in the stagnant eastern shadow zone, and, where the two bounding trajectories cross the interior of the basin, partition the subsurface layer into a ventilated zone, this shadow zone, and a western pool.

Consider a two-layer (above a motionless abyssal layer 3) planetary-geostrophic ocean on a beta-plane $f(y) = f_0 + \beta y > 0$, $\beta > 0$, in a basin $x_w < x < x_e$, $y_s < y < y_n$, with reduced gravities $\gamma_1, \gamma_2 > 0$ and downward Ekman pumping $w_e(x, y) \le 0$. Layer 1 of thickness $h_1$ outcrops along a latitude $y = y_2$, $y_s < y_2 < y_n$ (with $f_2 = f(y_2)$), so that $h_1 = 0$ for $y \ge y_2$, while layer 2 of thickness $h_2$ extends across the basin with total moving depth $h = h_1 + h_2$. On the eastern boundary $x = x_e$, no zonal flow fixes $h_1(x_e, y) = 0$ and $h(x_e, y) = H_0 > 0$. Define the wind-forcing function

$$
D_0^2(x, y) = -\frac{2 f(y)^2}{\beta}\int_x^{x_e} w_e(x', y)\,dx' \ge 0.
$$

Assume that $D_0^2(x_w, y_2) > 0$. South of the outcrop, the layer-2 trajectories from $(x_e, y_2)$ and from $(x_w, y_2)$, along which $h$ keeps the values $H_0$ and $\bigl(H_0^2 + D_0^2(x_w, y_2)/\gamma_2\bigr)^{1/2} > H_0$, then do not meet, but one of them can leave the basin through its western wall. At latitudes where both run inside the basin, each at one longitude and the first east of the second, the shadow zone lies east of the first, the western pool west of the second, and the ventilated zone between them. Items 2–4 describe the standard solution, with layer 2 at rest in the shadow zone, wherever these zones exist. The western pool can be empty: for constant $w_e < 0$ the depth relation in item 1 gives $h^2 < H_0^2 + D_0^2(x_w, y_2)/\gamma_2$ everywhere south of the outcrop, so the second trajectory leaves the basin at once.

Luyten, Pedlosky and Stommel (1983, Sections 2–3, eqs. (2.1)–(3.11), pp. 293–299), Pedlosky (1996, Chapter 4, Sections 4.3–4.6) and Vallis (2017, Section 20.6) state that south of the outcrop line ($y < y_2$) the steady inviscid planetary-geostrophic equations give:

1. **Sverdrup depth relation:** $\gamma_2 h^2 + \gamma_1 h_1^2 = \gamma_2 H_0^2 + D_0^2(x, y)$.
2. **Ventilated zone:** on streamlines originating at the outcrop $y = y_2$ where $q_2 = f/h_2 = f_2/h$, the layer thicknesses are

    $$
    h_2 = \frac{f}{f_2}\,h, \qquad h_1 = \left(1 - \frac{f}{f_2}\right)h, \qquad h^2 = \frac{\gamma_2 H_0^2 + D_0^2(x, y)}{\gamma_2 + \gamma_1(1 - f/f_2)^2}.
    $$

3. **Shadow zone:** east of the limiting trajectory emanating from $(x_e, y_2)$, characterized by $D_0^2(x, y) < \gamma_1 H_0^2(1 - f/f_2)^2$, layer 2 is stagnant ($h = H_0$, $\mathbf{u}_2 = \mathbf{0}$) and all Sverdrup transport is carried in layer 1 with $h_1 = D_0 / \sqrt{\gamma_1}$.
4. **Western pool:** west of the trajectory emanating from $(x_w, y_2)$, streamlines do not reach the outcrop $y = y_2$, so $q_2$ is not determined by outcrop boundary data alone.

## Depends on

- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Proof depends on

- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Sources

- J. R. Luyten, J. Pedlosky, and H. Stommel, *The ventilated thermocline*, J. Phys. Oceanogr. 13(2) (1983), 292–309, [DOI:10.1175/1520-0485(1983)013<0292:tvt>2.0.co;2](https://doi.org/10.1175/1520-0485(1983)013<0292:tvt>2.0.co;2), Sections 2–3, eqs. (2.1)–(3.11), pp. 293–299 (not read; unverified).
- J. Pedlosky, *Ocean Circulation Theory*, Springer (1996), [DOI:10.1007/978-3-662-03204-6](https://doi.org/10.1007/978-3-662-03204-6), Chapter 4, Sections 4.3–4.6 (not read; unverified).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417), Section 20.6 (not read; unverified).
