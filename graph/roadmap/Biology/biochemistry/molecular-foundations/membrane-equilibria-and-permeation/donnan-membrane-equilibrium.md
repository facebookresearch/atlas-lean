# Donnan membrane equilibrium

In a two-compartment Gibbs–Donnan equilibrium, every permeating ion obeys the common valence-normalized ratio $(c_{i,2}/c_{i,1})^{1/z_i} = \exp(-F\Delta\phi/(RT))$; in the equal-volume uni-univalent case with NaCl at $c_1 > 0$ against $\mathrm{R}^+\mathrm{Cl}^-$ at $c_2 \ge 0$, the unique equilibrium salt transfer is $\alpha = c_1^2/(2 c_1 + c_2)$ and the membrane potential is $\Delta\phi = \frac{RT}{F}\ln(1 + c_2/c_1)$.

**Setting.** Work in the [two-compartment Gibbs–Donnan equilibrium model](donnan-two-compartment-equilibrium-model.md) with $R, T, F > 0$, membrane potential $\Delta\phi = \phi_2 - \phi_1$, permeating ions $i = 1, \dots, n$ ($z_i \in \mathbb{Z} \setminus \{0\}$, $c_{i,1}, c_{i,2} > 0$), and impermeant charge equivalents $Q_1, Q_2$.

Initially compartment 1 contains NaCl at concentration $c_1>0$ and compartment 2 contains $\mathrm{R^+Cl^-}$ at $c_2\ge0$. At equilibrium a concentration $\alpha$ of NaCl has moved from 1 to 2:

$$\text{1: }[\mathrm{Na^+}]=[\mathrm{Cl^-}]=c_1-\alpha;\qquad \text{2: }[\mathrm{Na^+}]=\alpha,\ [\mathrm{R^+}]=c_2,\ [\mathrm{Cl^-}]=c_2+\alpha.$$

**Theorem.**

1. *Multi-ion Gibbs–Donnan ratio law.* For every permeating ion species $i \in \{1, \dots, n\}$,

    $$
    \Delta\phi = -\frac{R T}{z_i F}\ln\frac{c_{i,2}}{c_{i,1}} = \frac{R T}{z_i F}\ln\frac{c_{i,1}}{c_{i,2}},
    $$

    and consequently the valence-normalized concentration ratio takes the same species-independent value across all permeating ions:

    $$
    \left(\frac{c_{i,2}}{c_{i,1}}\right)^{1/z_i} = \exp\!\left(-\frac{F\,\Delta\phi}{R T}\right) \qquad (i = 1, \dots, n).
    $$

2. *Uni-univalent product rule and closed-form transfer.* In the equal-volume uni-univalent specialization ($V_1 = V_2 > 0$, $\mathrm{Na}^+$ and $\mathrm{Cl}^-$ with $Q_1 = 0$, $Q_2 = c_2 \ge 0$, initial NaCl concentration $c_1 > 0$ in compartment 1), with the set-up above, equality of the electrochemical potentials of $\mathrm{Na}^+$ and of $\mathrm{Cl}^-$ across the membrane implies the Donnan product rule:

    $$
    c_{\mathrm{Na},1}\,c_{\mathrm{Cl},1} = c_{\mathrm{Na},2}\,c_{\mathrm{Cl},2}, \qquad (c_1 - \alpha)^2 = \alpha(c_2 + \alpha),
    $$

    which has a unique solution $\alpha \in (0, c_1)$, namely

    $$
    \alpha = \frac{c_1^2}{2 c_1 + c_2}, \qquad \frac{\alpha}{c_1} = \frac{c_1}{2 c_1 + c_2}.
    $$

    In particular, $\alpha / c_1 = 1/2$ if and only if $c_2 = 0$, and $\alpha / c_1 \to 0$ as $c_2 \to \infty$ at fixed $c_1 > 0$.

3. *Membrane potential.* At that unique uni-univalent equilibrium,

    $$
    \Delta\phi = \frac{R T}{F}\ln\frac{c_1 - \alpha}{\alpha} = \frac{R T}{F}\ln\!\left(1 + \frac{c_2}{c_1}\right) \ge 0,
    $$

    with $\Delta\phi = 0$ if and only if $c_2 = 0$ and $\Delta\phi > 0$ whenever $c_2 > 0$.

## Depends on

- [Two-compartment Gibbs–Donnan equilibrium model](donnan-two-compartment-equilibrium-model.md)
- [Molar electrochemical potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential.md)

## Proof depends on


- [Two-compartment Gibbs–Donnan equilibrium model](donnan-two-compartment-equilibrium-model.md)
- [For zF ≠ 0, equal electrochemical potentials iff the Nernst voltage](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential-eq-iff.md)
- [Multi-ion Gibbs–Donnan ratio law](donnan-multi-ion-ratio-law.md)
- [Donnan product rule and salt transfer between equal volumes](donnan-product-rule-and-salt-transfer.md)
- [Donnan membrane potential between equal volumes](donnan-equal-volume-membrane-potential.md)

## Expansion

The remaining proof obligations are the equal-volume specializations on the two linked pages: the transfer law with its limiting cases and the voltage formula with its sign criteria.

## Sources

- J. Waniewski, M. Pietribiasi and L. Pstras, “Calculation of the Gibbs–Donnan factors for multi-ion solutions with non-permeating charge on both sides of a permselective membrane”, *Scientific Reports* 11 (2021), 22150, [PMC8589849.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC8589849/), Eqs. (1)–(4), the ideal-solution assumptions preceding Eq. (7), Eq. (34) and the opposite-valence case in Eqs. (46)–(48). The linked equal-volume results in terms of $c_1$ and $c_2$ are derived here.
- J. Waniewski, M. Pietribiasi and L. Pstras, "Calculation of the Gibbs–Donnan factors for multi-ion solutions with non-permeating charge on both sides of a permselective membrane", *Scientific Reports* 11 (2021), 22150, <https://doi.org/10.1038/s41598-021-00899-y> (PMC8589849): section "The Gibbs–Donnan theory for multi-ion solutions", Eqs. (1)–(4) and (7) (Nernst potential and common valence-normalized Gibbs–Donnan ratio); section "Equilibrium distribution of permeating ions among compartments", Eqs. (34)–(40) and (46)–(48) (closed-form mass-balanced uni-univalent equilibrium).
- M. J. Blandamer and J. C. R. Reis, *Topics in Thermodynamics of Solutions and Liquid Mixtures*, LibreTexts, Section 1.14.21 "Donnan Membrane Equilibria" (read at [chem.libretexts.org](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Topics_in_Thermodynamics_of_Solutions_and_Liquid_Mixtures/01%3A_Modules/1.24%3A_Misc/1.14.21%3A_Donnan_Membrane_Equilibria)): the two-compartment set-up at common $T$ and $p$, the chemical-potential equality, the product relation, Donnan's equation $\alpha^{\mathrm{eq}}/c_1=c_1/(2c_1+c_2)$ and its footnote derivation (the membrane potential is not stated in this section).
