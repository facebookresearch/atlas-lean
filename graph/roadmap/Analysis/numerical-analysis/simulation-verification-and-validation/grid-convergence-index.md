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

- "Fluid Dynamic and Thermal Performance of a V-Shape Slotted Cylinder", *Energies* 17(23) (2024), Article 6192, Section 3.1, Equation (13) for the coarse-grid GCI and Equation (12) for the fine-grid GCI, available as text in the publisher's HTML article. <https://www.MDPI.com/1996-1073/17/23/6192>
- J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn Research Center, NPARC Alliance CFD Verification and Validation tutorial, page last updated 10 February 2021, sections "Richardson Extrapolation" (relative error $\varepsilon = (f_2 - f_1)/f_1$ and estimated fractional error $E_1 = \varepsilon/(r^p - 1)$) and "Grid Convergence Index (GCI)" (the fine-grid and coarse-grid indices, the safety factors $3.0$ and $1.25$, and Roache's description of the index), with the worked example $\mathrm{GCI}_{12} = 0.103083\%$, $\mathrm{GCI}_{23} = 0.356249\%$. The formulas on this page are typeset there as images: $\mathrm{GCI}_{\text{fine}} = F_s|\varepsilon|/(r^p - 1)$, $\mathrm{GCI}_{\text{coarse}} = F_s|\varepsilon|r^p/(r^p - 1)$ and $\varepsilon = (f_2 - f_1)/f_1$. <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>
- P. J. Roache, "Perspective: A method for uniform reporting of grid refinement studies", *Journal of Fluids Engineering* 116(3) (1994), 405–413, doi:10.1115/1.2910291; the abstract, as given in its OSTI record, states the design aim (relating any grid refinement test approximately to a grid doubling with a second-order method), the basis in generalized Richardson extrapolation, and a separate form of the index for reporting coarse-grid solutions. <https://www.osti.gov/biblio/6817347>
- International Towing Tank Conference, *Uncertainty Analysis in CFD Verification and Validation, Methodology and Procedures*, ITTC Recommended Procedures and Guidelines 7.5-03-01-01, Revision 04, effective 2021, Section 4.4, "Estimating Uncertainties with Factors of Safety": the factor-of-safety approach of Roache, with $F_s = 1.25$ for careful grid studies and $F_s = 3$ when only two grids are used and the order is taken from its theoretical value. <https://www.ittc.info/media/9765/75-03-01-01.pdf>
