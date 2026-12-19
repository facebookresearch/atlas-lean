# Stern–Volmer fluorescence quenching model

In the Stern–Volmer photophysical model, a single emitting class of fluorophore decays by radiative and nonradiative first-order channels, while a free quencher reduces fluorescence dynamically via a bimolecular deactivation channel and statically via reversible ground-state dark complexation.

**Definition.** Consider a fluorophore with a single emitting excited state decaying by first-order radiative rate constant $k_f > 0$ and total nonradiative decay rate constant $k_{nr} \ge 0$. In the absence of quencher, its [excited-state lifetime](../../../../Chemistry/quantum-chemistry-and-spectroscopy/photophysics-of-molecular-emitters/excited-state-lifetime.md) and emission yield per prepared excited state (from [branching of competing decay channels](../../../../Chemistry/quantum-chemistry-and-spectroscopy/photophysics-of-molecular-emitters/branching-of-competing-decay-channels.md)) are

$$
\tau_0 = \frac{1}{k_f + k_{nr}} > 0, \qquad \phi_0 = \frac{k_f}{k_f + k_{nr}} = k_f \tau_0.
$$

Let a quencher be present at free molar concentration $[Q] \ge 0$, with intrinsic rate constants $k_f, k_{nr}$ unchanged:

1. *Dynamic (collisional) quenching.* Bimolecular encounters with rate constant $k_q \ge 0$ add a first-order excited-state deactivation channel of rate $k_q [Q]$, giving quenched lifetime and emission yield per prepared excited state

    $$
    \tau = \frac{1}{k_f + k_{nr} + k_q [Q]}, \qquad \phi = \frac{k_f}{k_f + k_{nr} + k_q [Q]} = k_f \tau,
    $$

    and **Stern–Volmer dynamic quenching constant** $K_{SV} = k_q \tau_0$.

2. *Static (ground-state complex) quenching.* Reversible $1{:}1$ binding of quencher to the ground-state fluorophore with equilibrium association constant $K_S \ge 0$ forms a non-fluorescent complex, leaving the fraction of uncomplexed emitting fluorophores (by the [single-class binding isotherm](../../protein-structure-and-function/ligand-binding-equilibria/single-class-binding-isotherm.md) at free concentration $[Q]$) equal to

    $$
    f_{\mathrm{free}} = \frac{1}{1 + K_S [Q]}.
    $$

3. *Measured fluorescence intensities.* Under constant excitation in the linear (non-saturating) excitation regime and an optically dilute (or inner-filter-corrected) sample with a common positive excitation, state-preparation, and detection factor $\alpha > 0$ for uncomplexed fluorophores, the unquenched and quenched intensities are

    $$
    F_0 = \alpha\,\phi_0 > 0, \qquad F = \alpha\,f_{\mathrm{free}}\,\phi > 0.
    $$

## Depends on

- [Lifetime of an excited state](../../../../Chemistry/quantum-chemistry-and-spectroscopy/photophysics-of-molecular-emitters/excited-state-lifetime.md)
- [Branching of competing first-order decay channels](../../../../Chemistry/quantum-chemistry-and-spectroscopy/photophysics-of-molecular-emitters/branching-of-competing-decay-channels.md)
- [Single-class binding isotherm](../../protein-structure-and-function/ligand-binding-equilibria/single-class-binding-isotherm.md)

## Proof depends on

None.

## Sources

- J. R. Lakowicz and G. Weber, "Quenching of fluorescence by oxygen. A probe for structural fluctuations in macromolecules", *Biochemistry* 12(21) (1973), 4161–4170, <https://doi.org/10.1021/bi00745a020> (PMC6959846): section "Experimental Procedures" (bimolecular quenching constant $k_+^*$, dynamic Stern–Volmer constant $K = k_+^* \tau_0$, static ground-state nonfluorescent complexation constant $K_s$, and lifetime behavior under dynamic vs static quenching).
- Providence College CHM 331 *Advanced Analytical Chemistry 1* (course lecture notes, page modified 2020-08-22), Section 10.3.4 "The Fluorescence Lifetime and Quenching" (<https://chem.libretexts.org/Courses/Providence_College/CHM_331_Advanced_Analytical_Chemistry_1/10:_Molecular_Luminescence_Spectrometry/10.03:_Applications_of_Photoluminescence_Methods/10.3.04:_The_Fluorescence_Lifetime_and_Quenching>): steady-state fluorescence intensity proportionality in the far-from-saturation linear-excitation regime and collisional lifetime/intensity ratio.
- S. E. Braslavsky, "Glossary of terms used in photochemistry, 3rd edition (IUPAC Recommendations 2006)", *Pure and Applied Chemistry* 79(3) (2007), 293–465, <https://doi.org/10.1351/pac200779030293>: entry "Stern–Volmer kinetic relationships" (pp. 429–430, Eqs. (1), (2), and (4)).
