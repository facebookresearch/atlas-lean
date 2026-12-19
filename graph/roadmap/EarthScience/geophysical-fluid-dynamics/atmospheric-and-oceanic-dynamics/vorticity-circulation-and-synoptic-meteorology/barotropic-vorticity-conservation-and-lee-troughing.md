# Barotropic potential-vorticity stretching and topographic lee troughing

For shallow-water flow conserving $(\zeta + f)/h$ on a beta-plane, a parcel starting with $\zeta = 0$ at $y_0$ in depth $H$ has $\zeta = f(y_0)h/H - f(y)$; a shallower column ($h < H$) with $y \ge y_0$ is anticyclonic, and downstream where $h = H$ again, with $\beta > 0$, it is cyclonic exactly where $y < y_0$.

Let $f(y) = f_0 + \beta y$ with $\beta \ge 0$, and consider a parcel of a rotating shallow-water flow whose column depth $h > 0$ (free surface minus topography) and relative vorticity $\zeta$ conserve potential vorticity along its trajectory, $D[(\zeta + f)/h]/Dt = 0$. Suppose that far upstream the parcel is at $y = y_0$ with $\zeta = 0$ and $h = H > 0$, and $f(y_0) > 0$. Then at every later point of its trajectory, with latitude coordinate $y$ and depth $h$,

$$
\zeta = f(y_0)\frac{h}{H} - f(y).
$$

**Over the ridge.** At any point with $h < H$ and $y \ge y_0$, $\zeta = f(y_0)(h/H - 1) - \beta(y - y_0) < 0$: the column is anticyclonic. If the parcel has already moved equatorward ($y < y_0$) the sign is not determined by these data alone.

**Downstream.** Where $h = H$ again, $\zeta = \beta(y_0 - y)$. If $\beta > 0$, this is cyclonic exactly when $y < y_0$ and anticyclonic exactly when $y > y_0$; if $\beta = 0$, then $\zeta = 0$ downstream whatever the displacement.

**Conditional lee trough.** For an eastward parcel whose relative vorticity over the ridge is dominated by trajectory curvature, the anticyclonic vorticity gives clockwise turning, a tendency toward equatorward motion; it does not by itself fix the net displacement. If the parcel ends downstream with $h = H$, at $y_{\mathrm{down}} < y_0$, and $\beta > 0$, the downstream statement gives $\zeta = \beta(y_0 - y_{\mathrm{down}}) > 0$, a cyclonic lee trough. The discussion stays in the Northern Hemisphere, $f > 0$ along the path. The resulting downstream oscillation is described by a separate linear model, steady barotropic Rossby waves in a uniform westerly on a beta-plane, which admits stationary waves only for westerly flow; see [Rossby wave group velocity and stationary wavenumber](rossby-wave-group-velocity-and-stationary-wavelength.md).

## Depends on

- [Shallow-water potential vorticity is conserved along a trajectory](../../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md)
- [Beta-plane approximation and Coriolis parameter linearization](../rotating-equations-and-balanced-winds/beta-plane-approximation-and-coriolis-parameter-linearization.md)

## Proof depends on

- [Shallow-water potential vorticity is conserved along a trajectory](../../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md)

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 4.4, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 6.4, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
