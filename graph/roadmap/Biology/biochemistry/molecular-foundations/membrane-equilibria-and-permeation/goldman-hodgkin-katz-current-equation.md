# Goldman–Hodgkin–Katz current equation

Under the constant-field membrane ion-transport model, the steady outward electric current density of one ion species is $I = P z F\,\psi(w)(C_{\mathrm{in}} e^w - C_{\mathrm{out}})$ with $P = D\beta/a$ and $w = z F V / (R T)$; when both bulk concentrations are positive, its unique zero is the Nernst potential.

**Setting.** Work in the [constant-field membrane ion-transport model](constant-field-membrane-transport-model.md) with $a, R, T, F, D, \beta > 0$, permeability $P = D\beta/a > 0$, ion valence $z \in \mathbb{Z} \setminus \{0\}$, bulk concentrations $C_{\mathrm{in}}, C_{\mathrm{out}} \ge 0$, membrane voltage $V \in \mathbb{R}$, reduced voltage $w = z F V / (R T)$, and Bernoulli factor $\psi(w) = w / (e^w - 1)$ ($\psi(0) = 1$) from the [constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md).

**Theorem.**

1. *Current–voltage relation.* The unique steady outward electric current density $I = z F J$ is

    $$
    I(V) = P z F\,\psi(w)\big(C_{\mathrm{in}} e^w - C_{\mathrm{out}}\big) = P z^2 \frac{F^2 V}{R T}\,\frac{C_{\mathrm{in}} e^{z F V / (R T)} - C_{\mathrm{out}}}{e^{z F V / (R T)} - 1} \qquad (V \neq 0),
    $$

    with continuous value at $V = 0$ given by

    $$
    I(0) = P z F\big(C_{\mathrm{in}} - C_{\mathrm{out}}\big).
    $$

2. *Zero-current characterization.* If $C_{\mathrm{in}} = C_{\mathrm{out}} = 0$, then $I(V) = 0$ for every $V \in \mathbb{R}$; if exactly one of $C_{\mathrm{in}}, C_{\mathrm{out}}$ is positive and the other is $0$, then $I(V) \neq 0$ for every $V \in \mathbb{R}$. If $C_{\mathrm{in}} > 0$ and $C_{\mathrm{out}} > 0$, then $I(V) = 0$ if and only if $V$ equals the [Nernst potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-potential.md):

    $$
    V = \frac{R T}{z F}\ln\frac{C_{\mathrm{out}}}{C_{\mathrm{in}}}.
    $$

## Depends on

- [Constant-field membrane ion-transport model](constant-field-membrane-transport-model.md)
- [Constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md)
- [Nernst potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-potential.md)

## Proof depends on


- [Constant-field membrane ion-transport model](constant-field-membrane-transport-model.md)
- [Constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md)
- [Nernst potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/nernst-potential.md)
- [Goldman current at nonzero voltage](goldman-current-at-nonzero-voltage.md)

## Expansion

The nonzero-voltage quotient is covered by the Goldman current at nonzero voltage. The current–voltage decomposition still requires source support for the all-voltage Bernoulli-factor form, including the unique steady current at zero voltage and its value as the continuous extension. The zero-current characterization requires a source that states all three cases: every voltage is a zero when both bulk concentrations vanish; no finite voltage is a zero when exactly one concentration is positive; and the Nernst potential is the unique zero when both concentrations are positive.

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field equation' in membrane ion transport", *Journal of General Physiology* 149(10) (2017), 911–920, <https://doi.org/10.1085/jgp.201711839> (PMC5688357): Introduction, Eq. (1); section "Electrolyte diffusion", Eq. (11); section "The Goldman current equation", Eq. (12); section "The Goldman equation for zero-current potential", Eq. (17) (Hodgkin–Katz permeability convention $P_i = u_i R T \beta_i / (F a)$); and Appendix A, Eqs. (A2)–(A12) (diffusion-coefficient derivation and Nernst reversal potential).
