# Flux-fraction formulation of growth balance analysis

Growth balance analysis describes a balanced exponentially growing cell by mass-fraction stoichiometry, turnover times and a fixed cellular density. Rescaling fluxes by the net growth $\mu\rho$ and concentrations by the density $\rho$ turns the growth rate into an explicit function of the flux fractions alone, and growth maximization into an optimization problem over flux fractions.

**Setting.** A growth balance analysis model is a triple $(M,\tau,\rho)$ with a fixed environment $x$.

- $M$ is a real matrix with rows indexed by internal reactants $i$ and columns by reactions $j$ (transport reactions $s$, enzymatic reactions $e$, and one ribosome reaction $r$). Its rows split into metabolites $m$ and one row $a$ for total protein, with $M^a_j=0$ for $j\ne r$ and $M^a_r>0$. Write $\gamma_j=\sum_iM^i_j$ for the column sums, with $\gamma_r=\gamma_e=0$ for ribosome and enzymatic reactions and $\gamma_s\ne0$ for every transport reaction $s$ (the source's Eq. (2)).
- $\tau=(\tau_j)$ are turnover-time functions $\tau_j(c,x)$ of the internal reactant concentrations $c$, each nonzero where defined.
- $\rho>0$ is the total internal mass concentration.

A **balanced growth state of the density-constrained model** with growth rate $\mu>0$ is a triple $(c,p,v)$ of reactant concentrations $c$, protein concentrations $p$ and fluxes $v$ (one per reaction) with

$$
Mv=\mu c,\qquad p=v\odot\tau(c,x),\qquad c^a=\sum_jp_j,\qquad \rho=\sum_ic^i,\qquad c\ge0,\qquad p\ge0,
$$

where $\odot$ is the entrywise product.

**Definition.** For such a state, the **biomass fractions** are $b=c/\rho$ and the **flux fractions** are $f=v/(\mu\rho)$. For $f\in\mathbb R^N$ ($N$ the number of reactions) write $\tau(f)=\tau(\rho Mf,x)$ where defined. The **growth function** is

$$
\mu(f)=\frac{M^a_rf_r}{f^{\mathsf T}\tau(f)}\qquad\text{wherever } f^{\mathsf T}\tau(f)\ne0,
$$

and the **flux-fraction growth optimization problem** is

$$
\text{maximize }\mu(f)\ \text{ over } f\in\mathbb R^N\quad\text{subject to}\quad \gamma^{\mathsf T}f=1,\qquad f\odot\tau(f)\ge0,\qquad Mf\ge0 .
$$

## Sources

- H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher, *Mathematical properties of optimal fluxes in cellular reaction networks at balanced growth*, PLoS Computational Biology 19 (2023) e1011156, <https://doi.org/10.1371/journal.pcbi.1011156>, published open-access version (PubMed Central PMC10275479): Results, "Growth modeling", Eqs. (2)–(8); "A reformulation in terms of flux fractions f", Eqs. (9)–(21).
