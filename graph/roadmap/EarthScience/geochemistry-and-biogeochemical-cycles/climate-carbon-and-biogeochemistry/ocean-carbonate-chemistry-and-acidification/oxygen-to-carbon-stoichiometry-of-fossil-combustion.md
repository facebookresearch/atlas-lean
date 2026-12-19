# Coupled atmospheric O2–CO2 budget and ocean–land carbon sink separation

Fossil combustion consumes atmospheric $\mathrm{O_2}$ in a known ratio to the carbon it burns, land photosynthesis returns $\mathrm{O_2}$ in another ratio, and ocean $\mathrm{CO_2}$ uptake exchanges no $\mathrm{O_2}$; given the emissions, the ratios and the ocean $\mathrm{O_2}$ flux, the observed $\mathrm{CO_2}$ and $\mathrm{O_2}$ changes fix the land and ocean sinks uniquely.

Over a time interval, let $F_{\mathrm{comb}}>0$ be carbon emitted by fossil-fuel combustion and $F_{\mathrm{proc}}\ge0$ carbon emitted without $\mathrm{O_2}$ consumption (such as carbonate calcination in cement production), with $F=F_{\mathrm{comb}}+F_{\mathrm{proc}}$; let $B\in\mathbb{R}$ be the net land-biosphere carbon uptake (positive for uptake, land-use emissions counted with negative sign) and $O\in\mathbb{R}$ the net ocean carbon uptake, all in mol C. Let $\Delta\mathrm{CO_2}$ and $\Delta\mathrm{O_2}$ be the changes of the atmospheric inventories in mol, and let $Z=\int J_{\mathrm{O_2}}\,dt$ be the time-integrated net ocean-to-air $\mathrm{O_2}$ flux over the interval, in mol $\mathrm{O_2}$ (concentration records in ppm and per meg are converted with fixed factors). Assume:

1. carbon balance: $\Delta\mathrm{CO_2}=F-B-O$;
2. oxygen balance: $\Delta\mathrm{O_2}=-\alpha_{\mathrm{comb}}F_{\mathrm{comb}}+\alpha_BB+Z$, where $\alpha_{\mathrm{comb}}>0$ is the oxidative ratio of combustion (mol $\mathrm{O_2}$ consumed per mol C burned, set by the fuel mix), $\alpha_B>0$ is the $\mathrm{O_2}$:C exchange ratio of the land biosphere, and ocean $\mathrm{CO_2}$ uptake contributes no $\mathrm{O_2}$ term.

**Theorem.** For known $F_{\mathrm{comb}}$, $F_{\mathrm{proc}}$, $\alpha_{\mathrm{comb}}$, $\alpha_B$ and independently supplied $Z$, the observed pair $(\Delta\mathrm{CO_2},\Delta\mathrm{O_2})$ determines the sinks uniquely:

$$
B=\frac{\Delta\mathrm{O_2}+\alpha_{\mathrm{comb}}F_{\mathrm{comb}}-Z}{\alpha_B},\qquad O=F-\Delta\mathrm{CO_2}-B .
$$

The map $(B,O)\mapsto(\Delta\mathrm{CO_2},\Delta\mathrm{O_2})$ is affine with linear part of determinant $\alpha_B\neq0$. An error $\varepsilon$ in $\Delta\mathrm{O_2}$ shifts $B$ by $\varepsilon/\alpha_B$ and $O$ by $-\varepsilon/\alpha_B$; an error $\varepsilon$ in $Z$ shifts them by $-\varepsilon/\alpha_B$ and $\varepsilon/\alpha_B$. If $Z$ is not supplied, the sinks are not identified: replacing $(B,O,Z)$ by $(B+u,\,O-u,\,Z-\alpha_Bu)$ for any $u\in\mathbb{R}$ leaves both observations unchanged.

## Depends on

- [Atmosphere–ocean–land total carbon changes only by external fluxes](../../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md)

## Proof depends on

- [Atmosphere–ocean–land total carbon changes only by external fluxes](../../carbon-cycle-reservoirs/carbon-atmosphere-ocean-land.md)

## Expansion

The oxygen balance is linear in $B$ alone, with coefficient $\alpha_B>0$, so it fixes $B$; the carbon balance then fixes $O$. The linear part of the map sends $(B,O)$ to $(-B-O,\ \alpha_BB)$, whose matrix has determinant $\alpha_B$. The error formulas are the partial derivatives of the two solution formulas. For the non-identifiability, the shift changes $F-B-O$ by $-u+u=0$ and $\alpha_BB+Z$ by $\alpha_Bu-\alpha_Bu=0$.

## Sources

- R. F. Keeling and S. R. Shertz, Seasonal and interannual variations in atmospheric oxygen and implications for the global carbon cycle, Nature 358 (1992), 723–727, [DOI:10.1038/358723a0](https://doi.org/10.1038/358723a0)
- M. L. Bender, M. Battle, and R. F. Keeling, The O2 balance of the atmosphere: A tool for studying the fate of fossil-fuel CO2, Annu. Rev. Energy Environ. 23 (1998), 207–223, [DOI:10.1146/annurev.energy.23.1.207](https://doi.org/10.1146/annurev.energy.23.1.207)
