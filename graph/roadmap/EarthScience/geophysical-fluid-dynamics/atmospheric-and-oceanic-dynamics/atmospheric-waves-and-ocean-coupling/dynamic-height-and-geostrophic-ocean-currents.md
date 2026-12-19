# Dynamic height anomaly and Helland–Hansen geostrophic ocean currents

Integrating hydrostatic balance between ocean pressure levels $p_1 < p_2$ gives the dynamic height anomaly $\Delta D = \int_{p_1}^{p_2}\delta\,dp$ of the specific-volume anomaly $\delta$, and geostrophy then fixes the velocity difference between the levels: $\mathbf{v}_g(p_1) - \mathbf{v}_g(p_2) = f^{-1}\mathbf{k}\times\nabla\Delta D$.

Let $0 \le p_1 < p_2$ be pressures in the water column, let the specific volume $\alpha = 1/\rho$ be continuous and the geopotential $\Phi$ of isobaric surfaces be $C^1$ in horizontal position, with hydrostatic balance $\partial\Phi/\partial p = -\alpha$ and geostrophic balance $\mathbf{v}_g = f^{-1}\mathbf{k}\times\nabla\Phi$ on each isobaric surface, where $f \ne 0$ is the local Coriolis parameter and $\nabla$ the horizontal gradient at fixed pressure. Define the specific-volume anomaly relative to the standard ocean (salinity 35, temperature $0\ ^\circ\mathrm{C}$),

$$
\delta(x, y, p) = \alpha(S, T, p) - \alpha(35, 0, p), \qquad \Delta D(x, y) = \int_{p_1}^{p_2}\delta\,dp.
$$

Then

$$
\mathbf{v}_g(p_1) - \mathbf{v}_g(p_2) = \frac{1}{f}\,\mathbf{k}\times\nabla\Delta D.
$$

With $p$ in pascals and $\delta$ in $\mathrm{m^3\,kg^{-1}}$, $\Delta D$ is a dynamic height in geopotential units, $\mathrm{m^2\,s^{-2}}$, not a length in meters. For two stations $A$ and $B$ a short distance $L$ apart, with unit vector $\mathbf{s}$ from $A$ to $B$, $\mathbf{n} = \mathbf{k}\times\mathbf{s}$, and a representative nonzero Coriolis parameter $f$ for the segment (for example its midpoint value), the Helland-Hansen station formula is

$$
\left(\mathbf{v}_g(p_1) - \mathbf{v}_g(p_2)\right)\cdot\mathbf{n} \approx \frac{\Delta D_B - \Delta D_A}{fL},
$$

where $\Delta D_B - \Delta D_A$ is exactly the integral of the along-track derivative $\mathbf{s}\cdot\nabla\Delta D$ over the segment, so the right side is the segment average of the exact pointwise relation when $f$ is constant. If $p_2$ is a level of no motion, this gives the absolute geostrophic velocity at $p_1$ relative to that deeper reference.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)
- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)
- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Expansion

Hydrostatic balance gives $\Phi(p_1) - \Phi(p_2) = \int_{p_1}^{p_2}\alpha\,dp = \int_{p_1}^{p_2}\alpha(35, 0, p)\,dp + \Delta D$, and the first integral does not depend on horizontal position. Taking $f^{-1}\mathbf{k}\times\nabla$ of both sides and using geostrophy at each level gives the result.

## Sources

- L. D. Talley, G. L. Pickard, W. J. Emery, and J. H. Swift, Descriptive Physical Oceanography, 6th ed., Academic Press (2011), Section 7.6, [DOI:10.1016/C2009-0-24322-4](https://doi.org/10.1016/C2009-0-24322-4)
- J. Marshall and R. A. Plumb, Atmosphere, Ocean, and Climate Dynamics, Academic Press (2008), Section 9.3
