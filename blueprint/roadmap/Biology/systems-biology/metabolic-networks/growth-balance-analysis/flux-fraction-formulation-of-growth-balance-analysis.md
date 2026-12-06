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

## Depends on

None.

## Proof depends on

None.

## Expansion

*Meaning of the constraints.* In flux fractions, mass conservation becomes $Mf=b$, independent of $\mu$; the density constraint $\sum_ib^i=1$ becomes the surface flux balance $\gamma^{\mathsf T}f=1$, which involves only transport reactions; $f\odot\tau(f)=p/(\mu\rho)\ge0$ and $Mf=b\ge0$ express nonnegative protein and reactant concentrations. The total protein mass fraction $b^a=M^a_rf_r$ equals $\mu f^{\mathsf T}\tau(f)$, which is how the growth function arises. A nonzero flux fraction must have the sign of its turnover time, so reaction directions are outputs, not inputs. The [correspondence with balanced growth states](balanced-growth-states-correspond-to-feasible-flux-fractions.md) is proved separately.

*Relation to the active-matrix formulation.* "Balanced growth state" here names a state of the density-constrained model $(M,\tau,\rho)$ just defined. The [active-matrix formulation](growth-equation-of-a-balanced-growth-state.md) instead fixes a positive composition and an active reaction set; its investment formula uses a full-column-rank matrix. The formulation here keeps all columns of $M$, permits inactive reactions ($f_j=0$), and uses the explicit density equation $\rho=\sum_i c^i$. No rank condition is imposed on $M$.

*Source conventions.* The source builds $M$ from the closed-system stoichiometric matrix by converting to mass units, normalizing each column so that its negative entries sum to $-1$ and its positive entries to $+1$, and dropping external reactant rows; in the source's convention $\tau_j<0$ for a reaction running backwards. It assumes $\mu\rho>0$ when defining flux fractions and that no turnover time vanishes.

## Sources

- H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher, *Mathematical properties of optimal fluxes in cellular reaction networks at balanced growth*, PLoS Computational Biology 19 (2023) e1011156, <https://doi.org/10.1371/journal.pcbi.1011156>, published open-access version (PubMed Central PMC10275479): Results, "Growth modeling", Eqs. (2)–(8); "A reformulation in terms of flux fractions f", Eqs. (9)–(21).
