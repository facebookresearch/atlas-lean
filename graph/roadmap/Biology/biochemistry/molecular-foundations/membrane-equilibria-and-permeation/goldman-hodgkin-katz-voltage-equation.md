# Goldman–Hodgkin–Katz voltage equation

The membrane potential at which the constant-field currents of $\mathrm{K}^+$, $\mathrm{Na}^+$, and $\mathrm{Cl}^-$ sum to zero is a unique permeability-weighted generalization of the Nernst potential, $V_r = \frac{R T}{F}\ln(A/B)$.

**Setting.** Consider monovalent ions $\mathrm{K}^+$ ($z = +1$), $\mathrm{Na}^+$ ($z = +1$), and $\mathrm{Cl}^-$ ($z = -1$) crossing the same membrane at common voltage $V \in \mathbb{R}$ and temperature $T > 0$ ($R, F > 0$), with voltage-independent permeabilities $P_{\mathrm{K}}, P_{\mathrm{Na}}, P_{\mathrm{Cl}} \ge 0$ and nonnegative bulk concentrations: each species with positive permeability obeys the [Goldman–Hodgkin–Katz current equation](goldman-hodgkin-katz-current-equation.md), while any impermeant species ($P = 0$) is omitted (contributes zero current). Define

$$
A = P_{\mathrm{K}}[\mathrm{K}]_{\mathrm{out}} + P_{\mathrm{Na}}[\mathrm{Na}]_{\mathrm{out}} + P_{\mathrm{Cl}}[\mathrm{Cl}]_{\mathrm{in}}, \qquad B = P_{\mathrm{K}}[\mathrm{K}]_{\mathrm{in}} + P_{\mathrm{Na}}[\mathrm{Na}]_{\mathrm{in}} + P_{\mathrm{Cl}}[\mathrm{Cl}]_{\mathrm{out}},
$$

and assume $A > 0$ and $B > 0$. Write $w = F V / (R T)$, let $I_{\mathrm{tot}}$ denote the sum of $I_{\mathrm{K}}$, $I_{\mathrm{Na}}$, and $I_{\mathrm{Cl}}$, and let $\psi(w) = w / (e^w - 1)$ ($\psi(0) = 1$) be the Bernoulli factor from the [constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md).

**Theorem.**

1. *Factored total current.* For every $V \in \mathbb{R}$, the total outward current density equals

    $$
    I_{\mathrm{tot}}(V) = F\,\psi(w)\big(B\,e^w - A\big).
    $$

2. *Unique reversal potential.* $I_{\mathrm{tot}}(V) = 0$ holds for a unique $V \in \mathbb{R}$, namely

    $$
    V_r = \frac{R T}{F}\ln\frac{A}{B} = \frac{R T}{F}\ln\frac{P_{\mathrm{K}}[\mathrm{K}]_{\mathrm{out}} + P_{\mathrm{Na}}[\mathrm{Na}]_{\mathrm{out}} + P_{\mathrm{Cl}}[\mathrm{Cl}]_{\mathrm{in}}}{P_{\mathrm{K}}[\mathrm{K}]_{\mathrm{in}} + P_{\mathrm{Na}}[\mathrm{Na}]_{\mathrm{in}} + P_{\mathrm{Cl}}[\mathrm{Cl}]_{\mathrm{out}}}.
    $$

    In particular, $V_r = 0$ if and only if $A = B$.

3. *Single-ion and bi-ionic reductions.* If only one of the three species has positive permeability (with positive inside and outside concentrations), $V_r$ equals its [Nernst potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-potential.md). In a bi-ionic configuration with two distinct permeant monovalent cations $X^+, Y^+$ (for instance, $\{X, Y\} = \{\mathrm{K}, \mathrm{Na}\}$ with $P_{\mathrm{Cl}} = 0$) where $X^+$ is present only outside ($P_X [X]_{\mathrm{out}} > 0$) and $Y^+$ is present only inside ($P_Y [Y]_{\mathrm{in}} > 0$), with all other permeant terms zero,

    $$
    V_r = \frac{R T}{F}\ln\frac{P_X [X]_{\mathrm{out}}}{P_Y [Y]_{\mathrm{in}}}.
    $$

## Depends on

- [Goldman–Hodgkin–Katz current equation](goldman-hodgkin-katz-current-equation.md)
- [Constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md)
- [Nernst potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-potential.md)

## Proof depends on


- [Goldman–Hodgkin–Katz current equation](goldman-hodgkin-katz-current-equation.md)
- [Constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md)
- [Nernst potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-potential.md)
- [Factored total current for potassium, sodium, and chloride](ghk-factored-total-current.md)
- [Unique reversal potential for potassium, sodium, and chloride](ghk-unique-reversal-potential.md)
- [Bi-ionic reversal potential for two monovalent cations](ghk-bi-ionic-cation-potential.md)

## Expansion

The remaining decomposition is a source-backed page identifying the mixed-ion GHK reversal potential with the permeant species' Nernst potential when exactly one of potassium, sodium, or chloride has positive permeability and that species has positive bulk concentrations on both sides. The identification must include the chloride case under the inside-minus-outside voltage convention.

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field equation' in membrane ion transport", *Journal of General Physiology* 149(10) (2017), 911–920, <https://doi.org/10.1085/jgp.201711839> (PMC5688357): Introduction, Eq. (2); section "The Goldman current equation", Eqs. (13a)–(14); section "The Goldman equation for zero-current potential", Eqs. (15)–(16); and section "Monovalent cation selectivity measured in bi-ionic potential experiments", Eq. (18).
