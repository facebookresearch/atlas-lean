# Donnan membrane potential between equal volumes

Consider a mass-balanced Gibbs–Donnan equilibrium of two ideal, fully dissociated solutions in compartments of equal fixed volume $V>0$. Initially compartment 1 contains NaCl at concentration $c_1>0$ and compartment 2 contains $\mathrm{R}^+\mathrm{Cl}^-$ at concentration $c_2\ge 0$. Only $\mathrm{Na}^+$ and $\mathrm{Cl}^-$ permeate the membrane. The impermeant charge concentrations in 1 and 2 are $0$ and $c_2$, respectively. For each permeating ion the standard chemical potential is the same on both sides.

Let $\alpha V$ be the amount of NaCl transferred from 1 to 2, so that the equilibrium sodium concentrations in 1 and 2 are $c_1-\alpha$ and $\alpha$, respectively, with $0<\alpha<c_1$. Let $R,T,F>0$ denote the gas constant, common absolute temperature and Faraday constant. For electric potentials $\phi_1,\phi_2$ in compartments 1 and 2, respectively, the voltage of 2 relative to 1 is

$$
\Delta\phi=\phi_2-\phi_1
=\frac{RT}{F}\ln\frac{c_1-\alpha}{\alpha}
=\frac{RT}{F}\ln\!\left(1+\frac{c_2}{c_1}\right)\ge 0.
$$

Thus $\Delta\phi=0$ if and only if $c_2=0$, and $\Delta\phi>0$ whenever $c_2>0$.

## Depends on

- [Two-compartment Gibbs–Donnan equilibrium model](donnan-two-compartment-equilibrium-model.md)

## Proof depends on

- [Donnan product rule and salt transfer between equal volumes](donnan-product-rule-and-salt-transfer.md)
- [For zF ≠ 0, equal electrochemical potentials iff the Nernst voltage](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential-eq-iff.md)
- [Equal concentrations give zero Nernst potential](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-potential-self.md)
- [Positivity criterion for the Nernst potential of a cation](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-potential-pos-iff.md)

## Expansion

The closed form in the two initial concentrations needs a proof with the sign convention $\phi_2-\phi_1$, including the zero-voltage case.

## Sources

- J. Waniewski, M. Pietribiasi and L. Pstras, “Calculation of the Gibbs–Donnan factors for multi-ion solutions with non-permeating charge on both sides of a permselective membrane”, *Scientific Reports* 11 (2021), 22150, [PMC8589849.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC8589849/), Eq. (3), the ideal-solution assumptions preceding Eq. (7), and Eq. (34), for the Nernst voltage convention, activities and mass balance. The equal-volume voltage formula and its sign criteria are derived here.
