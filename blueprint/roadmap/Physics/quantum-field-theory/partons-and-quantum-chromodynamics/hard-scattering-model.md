# Hard-scattering model of large-transverse-momentum hadron production

In the Field–Feynman hard-scattering model, the invariant cross section for $A + B \to h + X$ at large transverse momentum is an incoherent convolution: parton densities of $A$ and $B$, a two-to-two parton cross section, and the fragmentation density of the outgoing parton into $h$.

**Definition.** Fix the inputs:

- for each hadron $A$ and parton type $a$, a density $G_{A \to a} : (0, 1] \to [0, \infty)$, the number of partons $a$ in $A$ per unit longitudinal momentum fraction $x_a$;
- for each parton type $c$ and hadron $h$, a density $D_c^h : (0, 1] \to [0, \infty)$, the number of hadrons $h$ per unit momentum fraction $z_c$ in the fragmentation of $c$;
- for each parton subprocess $a + b \to c + d$, a differential cross section $d\hat\sigma/d\hat t\,(\hat s, \hat t)$, defined for $\hat s > 0$ and $-\hat s < \hat t < 0$.

For hadron momenta $p_A, p_B$ and a hadron momentum $p_h$, put $s = (p_A + p_B)^2$, $t = (p_A - p_h)^2$, $u = (p_B - p_h)^2$, all masses neglected, and for momentum fractions $x_a, x_b, z_c$ put

$$
\hat s = x_a x_b\, s, \qquad \hat t = x_a\, t / z_c, \qquad \hat u = x_b\, u / z_c .
$$

The model's invariant cross section is

$$
E\,\frac{d\sigma}{d^3p}(A + B \to h + X) = \sum_{a, b, c, d} \int_{x_a^{\min}}^{1} dx_a \int_{x_b^{\min}}^{1} dx_b\; G_{A \to a}(x_a)\, G_{B \to b}(x_b)\, D_c^h(z_c)\, \frac{1}{z_c}\, \frac{1}{\pi}\, \frac{d\hat\sigma}{d\hat t}(\hat s, \hat t;\, a + b \to c + d),
$$

where $z_c$ is fixed by the massless two-body constraint $\hat s + \hat t + \hat u = 0$, namely $z_c = -(x_a t + x_b u)/(x_a x_b s)$, and the limits $x_a^{\min}, x_b^{\min}$ are those for which $x_a, x_b, z_c \in (0, 1]$.

Assumptions built into the definition, each a modeling choice rather than a theorem: partons are collinear with their parent hadrons (no intrinsic transverse momentum); different subprocesses add incoherently; the densities do not depend on the hard scale (no scaling violations); and the fragmentation density does not depend on how parton $c$ was produced. In the 1977 paper $d\hat\sigma/d\hat t$ for quark–quark scattering was an empirical input fitted to data; in the 1978 paper with Fox it is the lowest-order QCD cross section, the densities depend on a scale, and partons carry transverse momentum.

## Depends on

None.

## Proof depends on

None.

## Expansion

The formula is the definition. A formalization must also fix the integration domain (the set of $x_a, x_b$ with $z_c \in (0, 1]$ for given $s, t, u$) and prove that the integral is finite for $p_\perp > 0$ under stated integrability hypotheses on $G$, $D$ and $d\hat\sigma/d\hat t$; on that domain $x_a, x_b$ stay away from $0$ and $\hat s \ge 4p_\perp^2$. Field and Feynman impose the momentum sum rule, their Eq. (3.1), $\sum_h \int_0^1 z\, D_q^h(z)\,dz = 1$, as a constraint on the fitted inputs. The power-law and recursive-jet pages build on this definition.

## Sources

- R. D. Field and R. P. Feynman, "Quark elastic scattering as a source of high-transverse-momentum mesons", Physical Review D 15 (1977), 2590–2616: Eq. (4.1)–(4.5), pp. 2601–2602; sum rule Eq. (3.1), p. 2595. https://doi.org/10.1103/PhysRevD.15.2590
- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, Sec. III. https://doi.org/10.1103/PhysRevD.18.3320
