# Power-law transverse-momentum scaling in the hard-scattering model

If every parton cross section in the hard-scattering model is homogeneous, $d\hat\sigma/d\hat t = \hat s^{-N}\phi(\hat t/\hat s)$, and the parton and fragmentation densities do not depend on any scale, then the hadron invariant cross section is exactly $p_\perp^{-2N}$ times a function of $x_\perp$ and the scattering angle.

**Theorem.** In the [hard-scattering model](hard-scattering-model.md), assume that for each subprocess $a + b \to c + d$ there is a function $\phi_{ab \to cd}$ on $(-1, 0)$ with

$$
\frac{d\hat\sigma}{d\hat t}(\hat s, \hat t;\, a + b \to c + d) = \hat s^{-N}\, \phi_{ab \to cd}(\hat t/\hat s)
$$

for one fixed real $N$, and that the model integral converges. Write $x_1 = -u/s$, $x_2 = -t/s$ (so that, for massless kinematics, $x_1 = \tfrac12 x_\perp \cot\tfrac12\theta$ and $x_2 = \tfrac12 x_\perp \tan\tfrac12\theta$, with $x_\perp = 2p_\perp/\sqrt s$ and $\theta$ the center-of-mass angle of $h$). Then there is a function $I$ of $(x_\perp, \theta)$ alone such that

$$
E\,\frac{d\sigma}{d^3p}(A + B \to h + X) = I(x_\perp, \theta)\, \big(p_\perp^2\big)^{-N} .
$$

The densities $G_{A \to a}$ and $D_c^h$ enter $I$ but not the power. Dimensionless couplings give $N = 2$ (the $p_\perp^{-4}$ law of vector-gluon exchange); Field and Feynman found the data of their time consistent with $N \approx 4$ and took $N = 4$ as an empirical choice, which is a fit, not a consequence of the theorem. In QCD the densities and the coupling depend on a scale, so the hypotheses fail and the exponent drifts with $p_\perp$; that is the subject of the 1978 paper with Fox.

## Depends on

- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)

## Proof depends on

- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)

## Expansion

Every quantity in the integrand except $\hat s^{-N} = (x_a x_b s)^{-N}$ depends on $s, t, u$ only through $x_1$ and $x_2$: $z_c = x_2/x_b + x_1/x_a$, $\hat t/\hat s = -x_2/(z_c x_b)$, and the limits $x_a^{\min}, x_b^{\min}$ are functions of $x_1, x_2$. So the integral is $s^{-N} J(x_1, x_2)$, and $s = 4p_\perp^2/x_\perp^2$ gives the stated form with $I = (x_\perp^2/4)^{N} J$. The power-counting idea predates Field and Feynman; they cite earlier hard-scattering and constituent-counting work.

## Sources

- R. D. Field and R. P. Feynman, "Quark elastic scattering as a source of high-transverse-momentum mesons", Physical Review D 15 (1977), 2590–2616: Eqs. (4.3)–(4.7), p. 2602. https://doi.org/10.1103/PhysRevD.15.2590
- S. M. Berman, J. D. Bjorken and J. B. Kogut, "Inclusive Processes at High Transverse Momentum", Physical Review D 4 (1971), 3388–3418. https://doi.org/10.1103/PhysRevD.4.3388
- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, Sec. I. https://doi.org/10.1103/PhysRevD.18.3320
