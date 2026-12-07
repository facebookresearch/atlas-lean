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

## Proof sketch

By the [Goldman–Hodgkin–Katz current equation](goldman-hodgkin-katz-current-equation.md), each monovalent cation ($z = +1$) contributes $P F\,\psi(w)(C_{\mathrm{in}} e^w - C_{\mathrm{out}})$. For chloride ($z = -1$, reduced voltage $-w$), the reflection identity of part 1 of the [constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md) rewrites its current as

$$
I_{\mathrm{Cl}}(V) = -P_{\mathrm{Cl}} F\,\psi(-w)\big([\mathrm{Cl}]_{\mathrm{in}} e^{-w} - [\mathrm{Cl}]_{\mathrm{out}}\big) = P_{\mathrm{Cl}} F\,\psi(w)\big([\mathrm{Cl}]_{\mathrm{out}} e^w - [\mathrm{Cl}]_{\mathrm{in}}\big).
$$

Summing the three contributions gives $I_{\mathrm{tot}}(V) = F\,\psi(w)(B e^w - A)$, proving part 1. Since $F > 0$ and $\psi(w) > 0$ for all $w \in \mathbb{R}$, $I_{\mathrm{tot}}(V) = 0 \iff B e^w = A$; since $A, B > 0$, this has the unique solution $w = \ln(A/B)$, i.e. $V = V_r = \frac{RT}{F}\ln(A/B)$, which vanishes iff $A = B$, proving part 2. Setting two permeabilities to zero yields the Nernst potential of the remaining species (with inside and outside swapped for $\mathrm{Cl}^-$ since $z = -1$), and substituting two monovalent cations $X^+$ (outside only) and $Y^+$ (inside only) into the same sum yields the bi-ionic formula, proving part 3.

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field equation' in membrane ion transport", *Journal of General Physiology* 149(10) (2017), 911–920, <https://doi.org/10.1085/jgp.201711839> (PMC5688357): Introduction, Eq. (2); section "The Goldman current equation", Eqs. (13a)–(14); section "The Goldman equation for zero-current potential", Eqs. (15)–(16); and section "Monovalent cation selectivity measured in bi-ionic potential experiments", Eq. (18).
