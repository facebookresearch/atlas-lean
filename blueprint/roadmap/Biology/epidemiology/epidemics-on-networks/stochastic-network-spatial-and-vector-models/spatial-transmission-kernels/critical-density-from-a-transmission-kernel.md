# Critical density from a transmission kernel

This page treats units (farms) spread over the plane with a constant density, an idealised continuum and not a finite set of locations. It asks how the early-outbreak reproduction number depends on that density, and at which density a single infected unit can start a major outbreak.

Let $h : [0, \infty) \to [0, \infty)$ be a measurable transmission kernel, the hazard per unit time with which an infectious unit infects a susceptible unit at distance $r$. Let every unit be infectious for the same fixed time $\bar T > 0$, so an infectious unit infects a susceptible unit at distance $r$ with probability $p(r) = 1 - e^{-h(r)\bar T}$. Let $\rho > 0$ be the density of units, the number of units per unit area, constant over the plane. The reproduction number $R$ is the expected number of units infected by one infectious unit in the early phase of an outbreak, when depletion of susceptibles is negligible. The expression below is a definition over the density $\rho$; it is not an exact equality for a finite planar point pattern.

Assume that the integral $\int_0^\infty p(r)\, r\, dr$ is finite and strictly positive. It is strictly positive unless $h = 0$ almost everywhere, and it is finite when $\int_0^\infty h(r)\, r\, dr < \infty$, because $p(r) \le h(r)\bar T$. For example, the common kernel $h(r) = h_0 / (1 + (r/r_0)^{\alpha})$, with $h_0 > 0$ the hazard at zero distance, $r_0 > 0$ the distance at which it halves and $\alpha > 2$, satisfies both conditions. A constant positive kernel does not, because then the integral diverges.

**Definition.** Under these assumptions, if units form a homogeneous planar pattern of density $\rho$ and the infectious period is fixed, then $R = 2\pi\rho \int_0^\infty p(r)\, r\, dr$ with $p(r) = 1 - e^{-h(r)\bar T}$, which is proportional to $\rho$; the threshold $R = 1$ defines the critical density

$$\rho_c \;=\; \Bigl(2\pi \int_0^\infty p(r)\, r\, dr\Bigr)^{-1},$$

so that $R = 1$ exactly when $\rho = \rho_c$ and $R > 1$ when $\rho > \rho_c$; within the model, $\rho_c$ is the density above which a single infected unit can start a major outbreak.

## Expansion

The definition replaces the sum over units $j$ at distances $r_{ij}$ from an infected unit $i$ by an integral against the intensity $\rho$ in polar coordinates, $\sum_j p(r_{ij}) \approx \int_0^\infty p(r)\, \rho\, 2\pi r\, dr$; solving $R = 1$ gives $\rho_c$.

## Sources

- G. J. Boender, T. J. Hagenaars, A. Bouma, G. Nodelijk, A. R. W. Elbers, M. C. M. de Jong, M. van Boven, "Risk maps for the spread of highly pathogenic avian influenza in poultry", *PLoS Computational Biology* 3(4) (2007) e71, Methods, "Modelling Approach and Reproduction Numbers", Equations 2–3, <https://doi.org/10.1371/journal.pcbi.0030071> (PMC1853123).
