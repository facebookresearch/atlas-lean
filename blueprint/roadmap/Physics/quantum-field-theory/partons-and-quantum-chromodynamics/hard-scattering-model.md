# Hard-scattering model of large-transverse-momentum hadron production

In the Field–Feynman hard-scattering model, the invariant cross section for $A + B \to h + X$ at large transverse momentum is an incoherent convolution of quark densities in $A$ and $B$, a quark–quark elastic cross section, and the fragmentation density of the scattered quark into $h$.

**Definition (Field and Feynman, Eq. (4.1)).** Fix the inputs:

- for each hadron $A$ and quark flavor $a$, a function $G_{A \to a}$ on $(0, 1]$, the probability density for the constituent $a$ of $A$ to carry the fractional longitudinal momentum $x_a$;
- for each quark flavor $c$ and hadron $h$, a function $D_c^h$ on $(0, 1]$, the probability density for $c$ to fragment into $h$ with fractional momentum $z_c$;
- a quark–quark elastic cross section $d\hat\sigma/d\hat t\,(\hat s, \hat t)$.

With $s = (p_A + p_B)^2$, $t = (p_A - p_h)^2$, $u = (p_B - p_h)^2$, masses neglected, and

$$
\hat s = x_a x_b\, s, \qquad \hat t = x_a\, t / z_c, \qquad \hat u = x_b\, u / z_c ,
$$

the model's invariant cross section for one assignment of flavors is

$$
E\,\frac{d\sigma}{d^3p}(A + B \to h + X) = \int_{x_a^{\min}}^{1} dx_a \int_{x_b^{\min}}^{1} dx_b\; G_{A \to a}(x_a)\, G_{B \to b}(x_b)\, D_c^h(z_c)\, \frac{1}{z_c}\, \frac{1}{\pi}\, \frac{d\hat\sigma}{d\hat t}(\hat s, \hat t;\, q_a + q_b \to q_a' + q_b'),
$$

where $z_c = x_2/x_b + x_1/x_a$ with $x_1 = -u/s$, $x_2 = -t/s$, from $\hat s + \hat t + \hat u = 0$, and $x_a^{\min}, x_b^{\min}$ are the limits that keep $x_a, x_b, z_c$ in $(0, 1]$. The full model adds this expression over quark flavors and over the two cases in which the fragmenting quark comes from the beam or from the target, with $t$ and $u$ interchanged.

**Assumptions, as the source states them.**

- High-$p_\perp$ hadrons come from "a single, hard, large-angle elastic scattering of quarks, one from the target and one from the beam", and the outgoing quarks fragment into jets (abstract, p. 2590).
- The fragmentation function of a quark "is independent of how the quark q was produced or of its color" (p. 2595).
- All quark–quark elastic amplitudes are taken independent of color and flavor; interference terms from the crossed exchange diagram are left out, and the quark–antiquark annihilation term is omitted as small (p. 2602).
- Transverse momenta of quarks in hadrons and of hadrons in jets, about 0.35 GeV, are neglected in Eq. (4.1) (p. 2602).
- The approximations "of relativistic quarks and scaling" are expected to hold for $p_\perp \gtrsim 2$ GeV/$c$ (p. 2591).
- $d\hat\sigma/d\hat t$ is "parametrized in a purely phenomenological way" and fitted to hadron data (abstract, p. 2590).

Feynman, Field and Fox (1978) change three of these inputs: they include scale breaking, the transverse momentum of quarks in hadrons, and quark–gluon and gluon–gluon subprocesses (abstract, p. 3320).

## Depends on

None.

## Proof depends on

None.

## Expansion

The formula is a definition. A formalization must fix the integration domain (Eqs. (4.5a,b) give $x_a^{\min}, x_b^{\min}$ in terms of $x_\perp$ and the center-of-mass angle) and prove that the integral is finite under stated integrability hypotheses on $G$, $D$ and $d\hat\sigma/d\hat t$; that finiteness statement is not in the source. Field and Feynman's momentum sum rule for fragmentation, their Eq. (3.1), $\sum_h \int_0^1 z\, D_q^h(z)\,dz = 1$, is a constraint on the fitted inputs.

## Sources

- R. D. Field and R. P. Feynman, "Quark elastic scattering as a source of high-transverse-momentum mesons", Physical Review D 15 (1977), 2590–2616: abstract, p. 2590; region of validity, p. 2591; fragmentation assumptions and Eq. (3.1), p. 2595; Eqs. (4.1)–(4.5) and the assumptions after them, pp. 2601–2602. https://doi.org/10.1103/PhysRevD.15.2590
- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, abstract, p. 3320. https://doi.org/10.1103/PhysRevD.18.3320
