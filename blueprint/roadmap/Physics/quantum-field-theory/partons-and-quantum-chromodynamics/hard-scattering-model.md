# Hard-scattering model of large-transverse-momentum hadron production

In the Field–Feynman hard-scattering model, the invariant cross section for $A + B \to h + X$ at large transverse momentum is an incoherent convolution of quark number densities in $A$ and $B$, a quark–quark elastic cross section, and the number density of hadrons $h$ in the jet of the scattered quark.

**Definition (Field and Feynman, Eqs. (4.1)–(4.5)).** Fix the inputs:

- for each hadron $A$ and quark flavor $a$, a function $G_{A \to a} : (0, 1] \to [0, \infty)$: $G_{A \to a}(x)\,dx$ is the mean number of quarks of type $a$ in $A$ with momentum fraction between $x$ and $x + dx$;
- for each quark flavor $c$ and hadron $h$, a function $D_c^h : (0, 1] \to [0, \infty)$: $D_c^h(z)\,dz$ is the mean number of hadrons of type $h$ in the jet of $c$ with momentum fraction between $z$ and $z + dz$;
- a quark–quark elastic cross section $d\hat\sigma/d\hat t\,(\hat s, \hat t) \ge 0$.

Masses are neglected. For hadron momenta with $s = (p_A + p_B)^2$, $t = (p_A - p_h)^2$, $u = (p_B - p_h)^2$, put $x_1 = -u/s$ and $x_2 = -t/s$, assume $x_1, x_2 > 0$ and $x_1 + x_2 < 1$, and let the integration domain be

$$
\Omega = \left\{ (x_a, x_b) \;:\; \frac{x_1}{1 - x_2} \le x_a \le 1,\ \ \frac{x_a x_2}{x_a - x_1} \le x_b \le 1 \right\}.
$$

On $\Omega$ put

$$
z_c = \frac{x_2}{x_b} + \frac{x_1}{x_a}, \qquad \hat s = x_a x_b\, s, \qquad \hat t = \frac{x_a\, t}{z_c}, \qquad \hat u = \frac{x_b\, u}{z_c},
$$

so that $0 < z_c \le 1$ and $\hat s + \hat t + \hat u = 0$. For one assignment of flavors, with $q_a$ from $A$, $q_b$ from $B$ and the fragmenting quark $c$ the scattered $q_a$, the model's invariant cross section is

$$
E\,\frac{d\sigma}{d^3p}(A + B \to h + X) = \iint_{\Omega} G_{A \to a}(x_a)\, G_{B \to b}(x_b)\, D_c^h(z_c)\, \frac{1}{z_c}\, \frac{1}{\pi}\, \frac{d\hat\sigma}{d\hat t}(\hat s, \hat t)\; dx_a\, dx_b .
$$

The full model adds this expression over quark flavors and over the two cases in which the fragmenting quark comes from the beam or from the target, with $t$ and $u$ interchanged.

**What the source states.** All locators are to the published article.

- $G_{h \to q}(x)$ is defined as "the number of quarks of type q with fraction of momentum between x and x + dx within a hadron of type h of high momentum" (Sec. II A, p. 2592). The proton densities obey the net-quark-number constraints Eqs. (2.2a–c): $\int_0^1 (u - \bar u)\,dx = 2$, $\int_0^1 (d - \bar d)\,dx = 1$, $\int_0^1 (s - \bar s)\,dx = 0$ (p. 2592).
- $D_q^h(z)$ is "the number of hadrons of type h with momentum fraction z ... per dz", "independent of how the quark q was produced or of its color" (Sec. III A, p. 2595). The model imposes the momentum constraint Eq. (3.1), $\sum_h \int_0^1 z\, D_q^h(z)\, dz = 1$, as an input condition, stated "neglecting the momentum of γ rays not identified as coming from π⁰" (p. 2595). Neither constraint is a consequence of the definition above.
- The convolution is Eq. (4.1) (p. 2601), with Eq. (4.2) for $\hat s, \hat t, \hat u$, Eqs. (4.3)–(4.4) for $z_c$ and $x_1, x_2$, and Eqs. (4.5a,b) for the lower limits $x_a^{\min} = x_\perp\cot\tfrac12\theta/(2 - x_\perp\tan\tfrac12\theta)$ and $x_b^{\min} = x_a x_\perp\tan\tfrac12\theta/(2x_a - x_\perp\cot\tfrac12\theta)$, which are the limits of $\Omega$ written with $x_\perp = 2p_\perp/\sqrt s$ and the center-of-mass angle $\theta$ (p. 2602).
- Model assumptions: a single hard, large-angle elastic scattering of quarks, one from the target and one from the beam (abstract, p. 2590); amplitudes independent of quark color and flavor, interference terms of the crossed diagram left out, and the quark–antiquark annihilation term omitted as small; transverse momenta of quarks in hadrons and of hadrons in jets neglected in Eq. (4.1) (p. 2602); validity expected for $p_\perp \gtrsim 2$ GeV/$c$ (p. 2591). The quark–quark cross section is "parametrized in a purely phenomenological way" and fitted (abstract, p. 2590); the fit is not part of the definition.

Feynman, Field and Fox (1978) change three of these inputs: they include scale breaking, the transverse momentum of quarks in hadrons, and quark–gluon and gluon–gluon subprocesses (abstract, p. 3320).

## Depends on

None.

## Proof depends on

None.

## Expansion

The formula is a definition. A formalization fixes measurability of the inputs and states finiteness of the integral as a separate hypothesis or lemma; the source states no finiteness result.

## Sources

- R. D. Field and R. P. Feynman, "Quark elastic scattering as a source of high-transverse-momentum mesons", Physical Review D 15 (1977), 2590–2616: abstract, p. 2590; p. 2591; Sec. II A and Eqs. (2.2a–c), p. 2592; Sec. III A and Eq. (3.1), p. 2595; Eqs. (4.1)–(4.5), pp. 2601–2602. https://doi.org/10.1103/PhysRevD.15.2590. Open copy of the published article in the authors' institutional repository: https://authors.library.caltech.edu/records/sh6yj-zya21
- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, abstract, p. 3320. https://doi.org/10.1103/PhysRevD.18.3320. Open copy of the published article: https://authors.library.caltech.edu/records/a8xmb-q6107
