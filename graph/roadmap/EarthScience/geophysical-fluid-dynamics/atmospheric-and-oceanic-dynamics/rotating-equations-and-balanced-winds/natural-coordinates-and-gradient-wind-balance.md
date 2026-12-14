# Gradient wind balance and the anticyclonic pressure-gradient bound

In steady frictionless flow along curved trajectories, speed $V$ balances centrifugal, Coriolis and pressure-gradient forces through $V^2/R + fV = -\partial\Phi/\partial n$; around a Northern Hemisphere high, a regular solution exists only for gradients up to $f^2\lvert R\rvert/4$, and its speed is at most $\min(f\lvert R\rvert/2, 2V_g)$.

On an isobaric surface use natural coordinates at a point where the horizontal velocity is $V\mathbf{t}$ with $V > 0$: $\mathbf{t}$ is the unit vector along the flow, $\mathbf{n} = \mathbf{k}\times\mathbf{t}$ points to its left, and $R \ne 0$ is the signed radius of curvature of the trajectory, positive when it turns counterclockwise (toward $\mathbf{n}$). Assume $f > 0$ (the Southern case follows by reflection, see below) and frictionless steady flow with trajectories equal to streamlines, so that the normal momentum balance is

$$
\frac{V^2}{R} + fV + \frac{\partial\Phi}{\partial n} = 0, \qquad V = -\frac{fR}{2} \pm\sqrt{\frac{f^2R^2}{4} - R\frac{\partial\Phi}{\partial n}}.
$$

Let $V_g = -f^{-1}\partial\Phi/\partial n$ be the geostrophic speed. Then, for the regular cases with $\partial\Phi/\partial n < 0$ (lower geopotential to the left of the flow):

**Regular low ($R > 0$).** Exactly one root is positive, $V = -fR/2 + \sqrt{f^2R^2/4 + R\lvert\partial\Phi/\partial n\rvert}$, and it is subgeostrophic, $0 < V < V_g$.

**Regular high ($R < 0$).** Write $A = f\lvert R\rvert$. Real roots exist if and only if $V_g \le A/4$, that is $\lvert\partial\Phi/\partial n\rvert \le f^2\lvert R\rvert/4$. The regular root, the one tending to $V_g$ as $\lvert R\rvert \to \infty$, is

$$
V = \frac{A}{2} - \sqrt{\frac{A^2}{4} - AV_g} = \frac{2V_g}{1 + \sqrt{1 - 4V_g/A}},
$$

so $V_g \le V \le \min(A/2, 2V_g)$, with $V = A/2 = 2V_g$ exactly when $V_g = A/4$.

In the Southern Hemisphere the same conclusions hold with the regular-high conditions $fR < 0$, $\partial\Phi/\partial n/f < 0$ and $\lvert\partial\Phi/\partial n\rvert \le f^2\lvert R\rvert/4$, and $V_g = -f^{-1}\partial\Phi/\partial n > 0$. Consequently, along regular anticyclonic flow whose curvature radius $\lvert R\rvert$ tends to zero, the pressure gradient must also tend to zero, while regular cyclonic flow admits arbitrarily strong gradients.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)
- [Isobaric pressure-coordinate primitive equations](isobaric-pressure-coordinate-equations.md)

## Proof depends on

- [Isobaric pressure-coordinate primitive equations](isobaric-pressure-coordinate-equations.md)

## Expansion

For $R < 0$ and $\partial\Phi/\partial n < 0$ the product $R\,\partial\Phi/\partial n = AV_g$ is positive, so the discriminant is $A^2/4 - AV_g$. Rationalizing gives the second form of $V$, whose denominator lies in $[1, 2]$; hence $V_g \le V \le 2V_g$, and $V \le A/2$ because the square root is nonnegative. For $R > 0$ the product $-R\,\partial\Phi/\partial n$ is positive, the roots have opposite signs, and $V < V_g$ follows from $V^2/R > 0$.

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 3.2.5, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
