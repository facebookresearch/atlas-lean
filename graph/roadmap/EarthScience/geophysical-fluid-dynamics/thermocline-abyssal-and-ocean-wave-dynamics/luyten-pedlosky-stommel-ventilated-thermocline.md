# Luyten–Pedlosky–Stommel ventilated thermocline theorem

In a layered planetary-geostrophic model of a subtropical gyre, Sverdrup balance and potential vorticity conservation in the subducted layer give closed-form layer depths and divide the gyre into a ventilated zone, a stagnant shadow zone and an unventilated western pool.

## Statement

Consider a $\beta$-plane basin $x_w<x<x_e$ with Coriolis parameter $f(y)>0$, two moving layers of thicknesses $h_1,h_2$ over a motionless abyss, total moving depth $h=h_1+h_2$, and reduced gravities $\gamma_1,\gamma_2>0$ across the two interfaces. The flow is hydrostatic, geostrophic and inviscid, layer $1$ is driven by an Ekman pumping $w_e(x,y)<0$, layer $2$ has thickness $H_0$ at the eastern boundary where $h_1=0$, and layer $1$ outcrops (vanishes) at latitude $y_2$, with $f_2=f(y_2)$. Define

$$
D_0^2(x,y)=-\frac{2f^2}{\beta}\int_x^{x_e}w_e(x',y)\,dx'\ \ge 0 .
$$

(i) Sverdrup balance of the total transport gives, throughout the gyre south of the outcrop,

$$
\gamma_2h^2+\gamma_1h_1^2=\gamma_2H_0^2+D_0^2 .
$$

(ii) Ventilated zone: south of $y_2$, on layer-2 streamlines (contours of $h$) that pass through the outcrop line, conservation of $f/h_2$ gives $h_2=fh/f_2$, $h_1=(1-f/f_2)h$, and

$$
h^2=\frac{H_0^2+D_0^2/\gamma_2}{1+\dfrac{\gamma_1}{\gamma_2}\left(1-\dfrac{f}{f_2}\right)^2}.
$$

(iii) Shadow zone: east of the layer-2 streamline leaving the eastern boundary at the outcrop latitude, layer $2$ is at rest, $h=H_0$ and $h_1=D_0/\sqrt{\gamma_1}$; the shadow-zone boundary is the curve $D_0^2=\gamma_1H_0^2(1-f/f_2)^2$.

(iv) Western pool: layer-2 streamlines south of $y_2$ that do not reach the outcrop line but connect to the western boundary bound a region whose potential vorticity is not set by ventilation; its eastern edge is the $h$-contour of the ventilated solution through the point $(x_w,y_2)$.

The solution is continuous in $h$ across these boundaries and exists provided the formulas give $0\le h_1\le h$ throughout the respective zones.

## Depends on

- [Geostrophic velocity](../geostrophic-balance/geostrophic-velocity.md)
- [Ekman pumping from divergence](../ekman-transport-and-ekman-pumping/ekman-pumping-divergence.md)
- [Sverdrup transport](../sverdrup-balance/sverdrup-transport.md)
- [Rhines–Young potential vorticity homogenization theorem](rhines-young-pv-homogenization.md)

## Proof depends on

- [Geostrophic velocity](../geostrophic-balance/geostrophic-velocity.md)
- [Sverdrup transport](../sverdrup-balance/sverdrup-transport.md)

## Sources

- J. R. Luyten, J. Pedlosky and H. Stommel, The ventilated thermocline, Journal of Physical Oceanography 13 (1983).
- J. Pedlosky and W. R. Young, Ventilation, potential-vorticity homogenization and the structure of the ocean circulation, Journal of Physical Oceanography 13 (1983).
- J. Pedlosky, Ocean Circulation Theory, Springer, 1996.
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press, 2017.
