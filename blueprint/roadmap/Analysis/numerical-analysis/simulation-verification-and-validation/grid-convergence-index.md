# Grid convergence index

Let $f_1$ and $f_2$ be the values of an output quantity computed on a fine grid of spacing $h_1$ and a coarser grid of spacing $h_2 = r h_1$, with refinement ratio $r > 1$ and $f_1 \ne 0$. Let $p > 0$ be an order of accuracy, either the formal order of the scheme or an [observed order](observed-order-of-accuracy.md) from a third grid, and let $F_s > 0$ be a factor of safety. With the relative difference

$$\varepsilon = \frac{f_2 - f_1}{f_1},$$

the **grid convergence index** of the fine-grid value and of the coarse-grid value are

$$\mathrm{GCI}_{\text{fine}} = \frac{F_s\,|\varepsilon|}{r^p - 1}, \qquad \mathrm{GCI}_{\text{coarse}} = \frac{F_s\,|\varepsilon|\,r^p}{r^p - 1} .$$

For three grids $h_1 < h_2 = r h_1 < h_3 = r h_2$, write $\mathrm{GCI}_{12}$ for the fine-grid index of the pair $(f_1, f_2)$ and $\mathrm{GCI}_{23}$ for the fine-grid index of the pair $(f_2, f_3)$, whose relative difference is $(f_3 - f_2)/f_2$. The recommended safety factor is $F_s = 3$ when only two grids are compared and $F_s = 1.25$ when three or more grids are used to estimate $p$.

The index is reported as an error band, usually in per cent, on the computed value. Roache designed it so that a refinement study with any ratio $r$ and order $p$ reports roughly the band that doubling the grid of a second-order method would give. The quotient $\varepsilon/(r^p - 1)$ is the Richardson estimate of the fractional discretization error of $f_1$, while the bare relative difference $|\varepsilon|$ is not an error estimate: taking $r$ close to $1$ makes it as small as one likes. What the index equals under a power-law error, and why the usual three-grid quotient $\mathrm{GCI}_{23}/(r^p\,\mathrm{GCI}_{12})$ carries no information about the asymptotic range when $p$ is the observed order, are on [the grid convergence index under a power-law error](grid-convergence-index-under-a-power-law-error.md).

## Depends on

- [Observed order of accuracy](observed-order-of-accuracy.md)

## Sources

- J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn Research Center, NPARC Alliance CFD Verification and Validation tutorial, page last updated 10 February 2021, sections "Richardson Extrapolation" (relative error $\varepsilon = (f_2 - f_1)/f_1$ and estimated fractional error $E_1 = \varepsilon/(r^p - 1)$) and "Grid Convergence Index (GCI)" (the fine-grid and coarse-grid indices, the safety factors $3.0$ and $1.25$, and Roache's description of the index), with the worked example $\mathrm{GCI}_{12} = 0.103083\%$, $\mathrm{GCI}_{23} = 0.356249\%$. <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>
