# Glacier equilibrium line altitude and linear mass-balance sensitivity

Under a linear specific mass-balance profile in elevation, glacier-wide balance equals the balance gradient times the area-weighted mean elevation minus the equilibrium line altitude, so zero glacier-wide annual surface balance holds exactly when these coincide; a uniform warming raises the equilibrium line by the warming divided by the lapse rate.

Let a glacier of fixed geometry have surface elevations in $[z_{\min}, z_{\max}]$ with area density $a(z) \ge 0$ per unit elevation, integrable and with total area $A = \int_{z_{\min}}^{z_{\max}} a(z)\,dz > 0$, and area-weighted mean elevation $\bar{z} = A^{-1}\int z\,a(z)\,dz$. Assume the specific surface balance over one balance year (in metres water equivalent) is linear in elevation,

$$
b(z) = \beta\,(z - z_{\mathrm{ELA}}),
$$

with mass-balance gradient $\beta > 0$ and equilibrium line altitude $z_{\mathrm{ELA}} \in \mathbb{R}$, where $b(z_{\mathrm{ELA}}) = 0$. Assume further that $b$ depends on elevation only through the local air temperature $T(z) = T_{\mathrm{ref}} - \Gamma(z - z_{\mathrm{ref}})$, with lapse rate $\Gamma > 0$: $b(z) = \phi\bigl(T(z)\bigr)$, where $\phi(T) = -(\beta/\Gamma)\bigl(T - T(z_{\mathrm{ELA}})\bigr)$ is affine on an interval $J$ containing both the baseline temperature range $T([z_{\min}, z_{\max}])$ and the warmed range $T([z_{\min}, z_{\max}]) + \Delta T$ for the warming $\Delta T \in \mathbb{R}$ considered (if $z_{\mathrm{ELA}}$ lies outside the glacier, it is defined by extrapolating this affine law).

**Theorem.** Then the glacier-wide specific surface balance is

$$
B = \frac{1}{A}\int_{z_{\min}}^{z_{\max}} b(z)\,a(z)\,dz = \beta\,(\bar{z} - z_{\mathrm{ELA}}),
$$

so $B = 0$ if and only if $z_{\mathrm{ELA}} = \bar{z}$, $B > 0$ if and only if $z_{\mathrm{ELA}} < \bar{z}$, and $B < 0$ if and only if $z_{\mathrm{ELA}} > \bar{z}$. If the air temperature rises uniformly by $\Delta T$, then on $[z_{\min}, z_{\max}]$ the new balance profile is $b_{\mathrm{new}}(z) = \beta\bigl(z - z_{\mathrm{ELA}}\bigr) - \beta\Delta T/\Gamma$, the equilibrium line rises by exactly

$$
\Delta z_{\mathrm{ELA}} = \frac{\Delta T}{\Gamma},
$$

and, before the geometry adjusts, the glacier-wide balance changes by $\Delta B = -\beta\,\Delta T/\Gamma$.

Proof sketch: linearity of the integral gives $B = \beta(\bar{z} - z_{\mathrm{ELA}})$, the continuous analogue of the [area-weighted band mean](../../../hydrology-and-surface-processes/part-01/glaciology/area-weighted-surface-balance.md). Under warming, $b_{\mathrm{new}}(z) = \phi\bigl(T(z) + \Delta T\bigr)$, and since $T(z) + \Delta T \in J$ the affine law gives $b_{\mathrm{new}}(z) = \beta\bigl(z - z_{\mathrm{ELA}} - \Delta T/\Gamma\bigr)$, whose zero is $z_{\mathrm{ELA}} + \Delta T/\Gamma$; averaging over $a(z)$ gives $\Delta B$. If $\phi$ were affine only on the baseline range, warmed temperatures outside it could follow a different law and these identities would hold only on the overlap.

Scope: $B$ is the surface term of the [whole-glacier mass budget](../../../hydrology-and-surface-processes/part-01/glaciology/glacier-mass-budget.md); internal, basal and frontal (calving) terms are excluded, so zero net mass change of a tidewater glacier needs more than $B = 0$, and even zero net mass change does not establish geometric equilibrium. Real balance profiles steepen in the ablation zone and flatten in the accumulation zone; the linear profile is a local approximation, and $\Delta B$ is the reference-surface sensitivity at fixed hypsometry.

## Depends on

- [Surface balance and total glacier mass change](../../../hydrology-and-surface-processes/part-01/glaciology/glacier-mass-budget.md)
- [From stake observations to glacier-wide surface balance](../../../hydrology-and-surface-processes/part-01/glaciology/area-weighted-surface-balance.md)

## Proof depends on

- [From stake observations to glacier-wide surface balance](../../../hydrology-and-surface-processes/part-01/glaciology/area-weighted-surface-balance.md)

## Sources

- W. S. B. Paterson, The Physics of Glaciers, 3rd ed., Pergamon (1994), Chapter 4, [DOI:10.1016/C2009-0-14802-X](https://doi.org/10.1016/C2009-0-14802-X)
- J. Oerlemans, Glaciers and Climate Change, Balkema (2001), Chapter 3
