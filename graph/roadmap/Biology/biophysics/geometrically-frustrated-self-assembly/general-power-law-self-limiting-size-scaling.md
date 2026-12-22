# Self-limiting equilibrium size equation of state and power-law scaling

In open-boundary self-limiting assembly well above the aggregation threshold, equilibrium widths satisfy the equation of state $\Sigma = (W^*)^2 \epsilon_{\mathrm{ex}}'(W^*)$ with $\epsilon_{\mathrm{ex}}''(W^*) > 0$; in the small-$W$ power-law regime, this balance selects a finite equilibrium width for any $\Sigma > 0$.

**Theorem (Hagan–Grason; Hackney–Amey–Grason).** Consider the open-boundary geometrically frustrated self-assembly free-energy density $\epsilon(W) = -\epsilon_0 + \frac{\Sigma}{W} + \epsilon_{\mathrm{ex}}(W)$ on $W \in (0, \infty)$ with $\Sigma > 0$ and smooth monotonically increasing excess energy $\epsilon_{\mathrm{ex}}(W)$.

**1. (Open-boundary equilibrium equation of state.)** Well above the critical aggregation concentration, equilibrium finite widths $W^* > 0$ satisfy the equation of state (Hagan and Grason 2021, Section III.B.1, Eq. (47))

$$
\Sigma = (W^*)^2\, \epsilon_{\mathrm{ex}}'(W^*),
$$

with local stability requiring $\epsilon_{\mathrm{ex}}''(W^*) > 0$.

**2. (Small-size power-law growth and quadratic frustrated XY domain scale.)** If the power-law growth of the excess energy $\epsilon_{\mathrm{ex}}(W) \simeq \frac{1}{2} k f_0^2 W^{2\eta}$ ($k > 0, f_0 > 0, \eta > 0$) extended to all size scales, the balance with surface energy $\Sigma/W$ would select a finite equilibrium size $W^*$ for any surface energy $\Sigma > 0$ (Hagan and Grason 2021, Section III.B.3, Eqs. (59)–(61)). In the two-dimensional frustrated XY lattice model ($\eta = 1$, quadratic frustration) with boundary energy $\Sigma > 0$, elastic stiffness $J > 0$, and frustration parameter $f > 0$, the characteristic defect-free domain width obeys (Hackney, Amey, and Grason 2023, Section II, Eq. (4))

$$
W_* \approx \ell_d \equiv \left(\frac{\Sigma / J}{f^2}\right)^{1/3}.
$$

## Depends on

- [Geometrically frustrated self-assembly free-energy density](geometrically-frustrated-assembly-free-energy-density.md)

## Proof depends on

- [Geometrically frustrated self-assembly free-energy density](geometrically-frustrated-assembly-free-energy-density.md)
- [Runaway coarsening without frustration (hypothesis-removal check)](unfrustrated-coarsening-hypothesis-removal-check.md)

## Sources

- M. F. Hagan and G. M. Grason, "Equilibrium mechanisms of self-limiting assembly", *Reviews of Modern Physics* 93 (2021), 025008, Section III.B.1 Eq. (47) and Section III.B.3 Eqs. (59)–(61), [doi:10.1103/RevModPhys.93.025008](https://doi.org/10.1103/RevModPhys.93.025008).
- N. W. Hackney, C. Amey, and G. M. Grason, "Dispersed, condensed, and self-limiting states of geometrically frustrated assembly", *Physical Review X* 13 (2023), 041010, Section II, Eq. (4), [doi:10.1103/PhysRevX.13.041010](https://doi.org/10.1103/PhysRevX.13.041010).
