# Donnan membrane equilibrium

In a two-compartment Gibbs–Donnan equilibrium, every permeating ion obeys the common valence-normalized ratio $(c_{i,2}/c_{i,1})^{1/z_i} = \exp(-F\Delta\phi/(RT))$; in the equal-volume uni-univalent case with NaCl at $c_1 > 0$ against $\mathrm{R}^+\mathrm{Cl}^-$ at $c_2 \ge 0$, the unique equilibrium salt transfer is $\alpha = c_1^2/(2 c_1 + c_2)$ and the membrane potential is $\Delta\phi = \frac{RT}{F}\ln(1 + c_2/c_1)$.

**Setting.** Work in the [two-compartment Gibbs–Donnan equilibrium model](donnan-two-compartment-equilibrium-model.md) with $R, T, F > 0$, membrane potential $\Delta\phi = \phi_2 - \phi_1$, permeating ions $i = 1, \dots, n$ ($z_i \in \mathbb{Z} \setminus \{0\}$, $c_{i,1}, c_{i,2} > 0$), and impermeant charge equivalents $Q_1, Q_2$.

**Theorem.**

1. *Multi-ion Gibbs–Donnan ratio law.* For every permeating ion species $i \in \{1, \dots, n\}$,

    $$
    \Delta\phi = -\frac{R T}{z_i F}\ln\frac{c_{i,2}}{c_{i,1}} = \frac{R T}{z_i F}\ln\frac{c_{i,1}}{c_{i,2}},
    $$

    and consequently the valence-normalized concentration ratio takes the same species-independent value across all permeating ions:

    $$
    \left(\frac{c_{i,2}}{c_{i,1}}\right)^{1/z_i} = \exp\!\left(-\frac{F\,\Delta\phi}{R T}\right) \qquad (i = 1, \dots, n).
    $$

2. *Uni-univalent product rule and closed-form transfer.* In the equal-volume uni-univalent specialization ($V_1 = V_2 > 0$, $\mathrm{Na}^+$ and $\mathrm{Cl}^-$ with $Q_1 = 0$, $Q_2 = c_2 \ge 0$, initial NaCl concentration $c_1 > 0$ in compartment 1), under the $\alpha$-parametrization there exists a membrane potential $\Delta\phi$ satisfying both ions' electrochemical equilibria if and only if the Donnan product rule holds:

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

## Proof sketch

Applying [for zF ≠ 0, equal electrochemical potentials iff the Nernst voltage](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential-eq-iff.md) with compartment 2 as inside and compartment 1 as outside gives $\Delta\phi = \frac{RT}{z_i F}\ln(c_{i,1}/c_{i,2})$ for every permeating ion $i$. Multiplying by $-z_i F/(RT)$, exponentiating, and taking the $1/z_i$ power yields part 1. In the equal-volume uni-univalent specialization ($z_{\mathrm{Na}} = +1$, $z_{\mathrm{Cl}} = -1$), equating the two ratios in part 1 gives the Donnan product rule $(c_1 - \alpha)^2 = \alpha(c_2 + \alpha)$ (equivalently Waniewski et al. Eqs. (40), (47)–(48) at $B = 1$, $\phi_{\mathrm{np},1} = 0$, $\phi_{\mathrm{np},2} = c_2/c_1$, which give $x = c_1/(c_1 + c_2)$). Expanding cancels $\alpha^2$ and leaves $c_1^2 = (2 c_1 + c_2)\alpha$, giving the unique root $\alpha = c_1^2/(2 c_1 + c_2) \in (0, c_1)$ and part 2. Finally, $(c_1 - \alpha)/\alpha = (c_1 + c_2)/c_1 = 1 + c_2/c_1$, which substituted into part 1 for $\mathrm{Na}^+$ gives part 3.

## Sources

- J. Waniewski, M. Pietribiasi and L. Pstras, "Calculation of the Gibbs–Donnan factors for multi-ion solutions with non-permeating charge on both sides of a permselective membrane", *Scientific Reports* 11 (2021), 22150, <https://doi.org/10.1038/s41598-021-00899-y> (PMC8589849): section "The Gibbs–Donnan theory for multi-ion solutions", Eqs. (1)–(4) and (7) (Nernst potential and common valence-normalized Gibbs–Donnan ratio); section "Equilibrium distribution of permeating ions among compartments", Eqs. (34)–(40) and (46)–(48) (closed-form mass-balanced uni-univalent equilibrium).
