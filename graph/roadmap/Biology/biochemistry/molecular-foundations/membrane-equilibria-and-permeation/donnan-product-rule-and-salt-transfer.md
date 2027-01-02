# Donnan product rule and salt transfer between equal volumes

In the two-compartment Gibbs–Donnan model, let each compartment have the same fixed volume $V>0$. Initially compartment 1 contains NaCl at concentration $c_1>0$ and compartment 2 contains $\mathrm{R}^+\mathrm{Cl}^-$ at concentration $c_2\ge 0$. Only $\mathrm{Na}^+$ and $\mathrm{Cl}^-$ permeate the membrane. The fixed charge concentrations are $0$ in compartment 1 and $c_2$ in compartment 2.

Assume ideal, fully dissociated solutions with positive gas constant, common absolute temperature and Faraday constant. Write $c_{i,k}$ for the molar concentration of ion $i$ in compartment $k$. For a transfer of $\alpha V$ moles of NaCl from 1 to 2, with $0<\alpha<c_1$, the concentrations are

$$
c_{\mathrm{Na},1}=c_{\mathrm{Cl},1}=c_1-\alpha,\qquad
c_{\mathrm{Na},2}=\alpha,\qquad c_{\mathrm{Cl},2}=c_2+\alpha.
$$

Use the same standard chemical potential on both sides for each ion. If the molar electrochemical potential of each permeating ion agrees across the membrane, then the concentration products agree:

$$
c_{\mathrm{Na},1}c_{\mathrm{Cl},1}=c_{\mathrm{Na},2}c_{\mathrm{Cl},2},\qquad
(c_1-\alpha)^2=\alpha(c_2+\alpha).
$$

For every $c_1>0$ and $c_2\ge 0$ this equation has exactly one solution in $(0,c_1)$. The amount transferred per unit volume and the fraction of the initial NaCl transferred are

$$
\alpha=\frac{c_1^2}{2c_1+c_2},\qquad
\frac{\alpha}{c_1}=\frac{c_1}{2c_1+c_2}.
$$

The fraction $\alpha/c_1$ equals $1/2$ if and only if $c_2=0$. For fixed $c_1>0$, it tends to zero as $c_2\to+\infty$.

## Depends on

- [Two-compartment Gibbs–Donnan equilibrium model](donnan-two-compartment-equilibrium-model.md)
- [Molar electrochemical potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential.md)

## Proof depends on

- [For zF ≠ 0, equal electrochemical potentials iff the Nernst voltage](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential-eq-iff.md)
- [Multi-ion Gibbs–Donnan ratio law](donnan-multi-ion-ratio-law.md)

## Expansion

The equal-volume transfer law needs a proof covering uniqueness in the physical interval, the half-transfer criterion and the limit at fixed $c_1$.

## Sources

- J. Waniewski, M. Pietribiasi and L. Pstras, “Calculation of the Gibbs–Donnan factors for multi-ion solutions with non-permeating charge on both sides of a permselective membrane”, *Scientific Reports* 11 (2021), 22150, [PMC8589849.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC8589849/), Eqs. (1)–(4), the ideal-solution assumptions preceding Eq. (7), and Eq. (34), for the charge, voltage and mass balance conventions. The product rule and equal-volume transfer result, including the criterion and limit, are derived here.
