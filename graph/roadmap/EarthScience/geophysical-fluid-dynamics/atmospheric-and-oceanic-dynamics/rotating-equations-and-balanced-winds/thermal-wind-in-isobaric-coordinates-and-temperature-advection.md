# Isobaric thermal wind and the veering–backing temperature advection rule

On an $f$-plane in pressure coordinates the geostrophic wind shear obeys $\partial\mathbf{v}_g/\partial\ln p = -(R_d/f)\mathbf{k}\times\nabla_pT$; consequently, in the Northern Hemisphere, geostrophic warm advection occurs exactly where the wind veers (turns clockwise) with height, and cold advection where it backs.

Let $f \ne 0$ be constant, let $\Phi \in C^2$ on isobaric surfaces with hydrostatic balance $\partial\Phi/\partial\ln p = -R_dT$ for dry ideal gas, and let $\mathbf{v}_g = f^{-1}\mathbf{k}\times\nabla_p\Phi$. Then

$$
\frac{\partial\mathbf{v}_g}{\partial\ln p} = -\frac{R_d}{f}\,\mathbf{k}\times\nabla_pT.
$$

At a point where $\mathbf{v}_g \ne 0$, write $\mathbf{v}_g = V(\cos\alpha, \sin\alpha)$ with $V > 0$ and $\alpha$ the direction toward which the wind blows, measured counterclockwise from east and $C^1$ in $\ln p$. Then the geostrophic temperature advection satisfies

$$
-\mathbf{v}_g\cdot\nabla_pT = \frac{f}{R_d}\,V^2\,\frac{\partial\alpha}{\partial\ln p}.
$$

Since height increases as $\ln p$ decreases, veering with height (clockwise turning, $\alpha$ decreasing upward) means $\partial\alpha/\partial\ln p > 0$. Hence for $f > 0$ there is warm advection if and only if the wind veers with height, cold advection if and only if it backs, and no advection where the direction is constant in height; for $f < 0$ the rule reverses.

## Depends on

- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)
- [Isobaric pressure-coordinate primitive equations](isobaric-pressure-coordinate-equations.md)

## Proof depends on

- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)
- [Isobaric pressure-coordinate primitive equations](isobaric-pressure-coordinate-equations.md)

## Expansion

Applying $\mathbf{k}\times$ to the shear equation gives $\nabla_pT = (f/R_d)\,\mathbf{k}\times\partial_{\ln p}\mathbf{v}_g$, so $-\mathbf{v}_g\cdot\nabla_pT = (f/R_d)\,\mathbf{k}\cdot(\mathbf{v}_g\times\partial_{\ln p}\mathbf{v}_g)$. With $\mathbf{v}_g = V(\cos\alpha, \sin\alpha)$ the vertical component of $\mathbf{v}_g\times\partial_{\ln p}\mathbf{v}_g$ is $V^2\,\partial\alpha/\partial\ln p$.

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 3.4, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
