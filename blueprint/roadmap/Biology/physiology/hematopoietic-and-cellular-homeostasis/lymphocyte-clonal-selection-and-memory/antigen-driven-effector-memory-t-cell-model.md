# Antigen-driven effector and memory T-cell model

A three-population within-host ODE system models acute pathogen clearance coupled to antigen-stimulated clonal expansion of effector T cells, post-peak apoptotic contraction, and differentiation into long-lived memory T cells.

**Definition.** Let $P(t) \ge 0$ denote pathogen (or antigen) load, $E(t) \ge 0$ denote antigen-specific effector T-cell abundance, and $M(t) \ge 0$ denote memory T-cell abundance. Fix positive parameters: pathogen growth rate $r_P > 0$, effector-mediated killing rate $k_P > 0$, maximal effector proliferation rate $\rho > 0$, half-saturation antigen constant $K_P > 0$, effector contraction (death) rate $\delta_E > 0$, effector-to-memory differentiation rate $f_M \ge 0$, and memory decay rate $\delta_M \ge 0$. The **antigen-driven effector–memory T-cell model** is

$$\frac{dP}{dt} = r_P P - k_P E P,$$

$$\frac{dE}{dt} = \rho\,\frac{P}{K_P + P}\,E - (\delta_E + f_M)\,E,$$

$$\frac{dM}{dt} = f_M\,E - \delta_M\,M,$$

with nonnegative initial data $P(0) > 0$, $E(0) = E_0 > 0$, and $M(0) = 0$.

## Remarks

This three-compartment ODE is a standard canonical synthesis of the antigen-driven effector proliferation, contraction, and memory-differentiation frameworks reviewed by Antia, Ganusov, and Ahmed (2005) and Wodarz (2007).

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Antia, V. V. Ganusov, and R. Ahmed, "The role of models in understanding $\mathrm{CD8}^+$ T-cell memory", *Nature Reviews Immunology* 5(2) (2005), 101–111 (antigen-driven effector–memory T-cell modeling framework), <https://doi.org/10.1038/nri1550>.
- D. Wodarz, *Killer Cell Dynamics: Mathematical and Computational Approaches to Immunology*, Springer (2007), Chapter 3 (effector and memory T-cell dynamics), <https://doi.org/10.1007/978-0-387-68733-9>.
