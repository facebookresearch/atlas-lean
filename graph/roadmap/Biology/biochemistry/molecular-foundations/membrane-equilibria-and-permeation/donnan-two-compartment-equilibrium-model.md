# Two-compartment Gibbs–Donnan equilibrium model

Two bulk-electroneutral ideal electrolyte solutions separated by a permselective membrane at common temperature and fixed compartment volumes reach Gibbs–Donnan equilibrium when both compartments are electrically neutral and every permeating ion species has equal molar electrochemical potential across the membrane.

**Definition.** Fix positive physical constants $R, T, F > 0$ (gas constant, absolute temperature, Faraday constant) and fixed compartment volumes $V_1, V_2 > 0$ separated by a permselective membrane, neglecting hydrostatic-pressure differences, solvent volume shifts, ion pairing, and active transport. Consider $n \ge 1$ fully dissociated permeating ion species with nonzero integer valences $z_1, \dots, z_n \in \mathbb{Z} \setminus \{0\}$, positive ideal equilibrium concentrations $c_{i,1}, c_{i,2} > 0$, and fixed non-permeating charge equivalents $Q_k = Z_{\mathrm{np},k} C_{\mathrm{np},k}$ in each compartment $k \in \{1, 2\}$ (where $Z_{\mathrm{np},k}$ is the average charge number and $C_{\mathrm{np},k}$ the total molar concentration of non-permeating species), with electric potentials $\phi_1, \phi_2 \in \mathbb{R}$ ($\Delta\phi = \phi_2 - \phi_1$).

A configuration $(c_{i,1}, c_{i,2}, \phi_1, \phi_2)$ is a **two-compartment Gibbs–Donnan equilibrium** when:

1. *Bulk electroneutrality* holds in both compartments:

    $$
    \sum_{i=1}^n z_i c_{i,1} + Q_1 = 0, \qquad \sum_{i=1}^n z_i c_{i,2} + Q_2 = 0.
    $$

2. *Intercompartment electrochemical equilibrium* holds for every permeating species $i \in \{1, \dots, n\}$: its [molar electrochemical potentials](../../../mathematical-neuroscience/membranes-excitability-and-single-neurons/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential.md) with a common standard chemical potential $\mu_i^\circ$ satisfy

    $$
    \mu_i^\circ + R T \ln c_{i,1} + z_i F \phi_1 = \mu_i^\circ + R T \ln c_{i,2} + z_i F \phi_2.
    $$

Given prescribed total ion amounts $M_1, \dots, M_n > 0$, a **mass-balanced Gibbs–Donnan equilibrium** additionally satisfies

$$
c_{i,1} V_1 + c_{i,2} V_2 = M_i \qquad (i = 1, \dots, n).
$$

## Depends on

- [Molar electrochemical potential of an ion species](../../../mathematical-neuroscience/membranes-excitability-and-single-neurons/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential.md)

## Proof depends on

None.

## Related topics

- [Donnan membrane equilibrium](donnan-membrane-equilibrium.md) derives the multi-ion Gibbs–Donnan ratio law and the closed-form equal-volume uni-univalent salt transfer and membrane potential.

## Sources

- J. Waniewski, M. Pietribiasi and L. Pstras, "Calculation of the Gibbs–Donnan factors for multi-ion solutions with non-permeating charge on both sides of a permselective membrane", *Scientific Reports* 11 (2021), 22150, <https://doi.org/10.1038/s41598-021-00899-y> (PMC8589849): section "The Gibbs–Donnan theory for multi-ion solutions", Eqs. (1)–(4) (electroneutrality, electrochemical-potential equilibrium, ideal solutions $a_i = c_i$), and section "Equilibrium distribution of permeating ions among compartments", Eq. (34) (ion mass balance).
