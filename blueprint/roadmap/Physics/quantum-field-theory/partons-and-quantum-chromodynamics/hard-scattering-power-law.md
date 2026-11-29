# Power-law transverse-momentum scaling in the hard-scattering model

If the quark cross section in the hard-scattering model is homogeneous, $d\hat\sigma/d\hat t = \hat s^{-N}\phi(\hat t/\hat s)$, and the quark and fragmentation densities do not depend on any scale, then the hadron invariant cross section is exactly $p_\perp^{-2N}$ times a function of $x_\perp$ and the scattering angle.

**Exact-homogeneity target (deferred).** In the [hard-scattering model](hard-scattering-model.md), assume that there is a function $\phi$ on $(-1, 0)$ with

$$
\frac{d\hat\sigma}{d\hat t}(\hat s, \hat t) = \hat s^{-N}\, \phi(\hat t/\hat s)
$$

for one fixed real $N$, that $G_{A \to a}$, $G_{B \to b}$ and $D_c^h$ depend on their momentum fractions only, and that the model integral converges. Write $x_\perp = 2p_\perp/\sqrt s$ and $\theta$ for the center-of-mass angle of $h$, so that $x_1 = -u/s = \tfrac12 x_\perp \cot\tfrac12\theta$ and $x_2 = -t/s = \tfrac12 x_\perp \tan\tfrac12\theta$. Then there is a function $I$ of $(x_\perp, \theta)$ alone such that

$$
E\,\frac{d\sigma}{d^3p}(A + B \to h + X) = I(x_\perp, \theta)\, \big(p_\perp^2\big)^{-N} .
$$

**What the source states and what is added.** Field and Feynman suppose that the quark elastic cross section "behaves at large $s$ and $t$ like" $d\hat\sigma/d\hat t \sim \hat s^{-N} f(\hat t/\hat s)$, "a homogeneous function of energy² of dimension $N$", Eq. (4.6), and state that Eq. (4.1) then yields an invariant cross section "of the asymptotic form" $I(x_\perp, \theta_{\mathrm{c.m.}})/(p_\perp^2)^N$, Eq. (4.7) (p. 2602). They report that single-meson data "seem to scale in this way and to give $N \approx 4$" and, "for simplicity", take $N = 4$ (p. 2602); their fitted cross section, proportional to $1/(\hat s\,\hat t^{\,3})$, has that degree (abstract, p. 2590). The introduction (p. 2590) contrasts the expectation from field theories, a fall "nearly as $p_\perp^{-4}$ (with possible logarithmic modifications)", with data closer to $p_\perp^{-8}$. The theorem states the exact version of the source's asymptotic claim under exact homogeneity and scale-free densities; the source states only the asymptotic form. The value $N = 4$ is a fit, not part of the theorem. In QCD the densities and the coupling depend on a scale and the hypotheses fail; Feynman, Field and Fox report an "apparent approximate" $1/p_\perp^8$ behavior in the energy range then observed (abstract, p. 3320).

## Depends on

- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)

## Proof depends on

- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)

## Expansion

**Source hold.** The published conclusion is asymptotic. For an exact result, make the convergence and scale-independence of the integration domain and inputs explicit and check the change of scale at fixed $x_\perp$ and angle. Do not identify the fitted exponent with an exact prediction of QCD.

Every quantity in the integrand except $\hat s^{-N} = (x_a x_b s)^{-N}$ depends on $s, t, u$ only through $x_1$ and $x_2$: $z_c = x_2/x_b + x_1/x_a$, $\hat t/\hat s = -x_2/(z_c x_b)$, and the integration limits are functions of $x_1, x_2$. So the integral is $s^{-N} J(x_1, x_2)$, and $s = 4p_\perp^2/x_\perp^2$ gives the stated form.

## Sources

- R. D. Field and R. P. Feynman, "Quark elastic scattering as a source of high-transverse-momentum mesons", Physical Review D 15 (1977), 2590–2616: abstract and introduction, p. 2590; Eqs. (4.3)–(4.7) and the choice $N = 4$, p. 2602. https://doi.org/10.1103/PhysRevD.15.2590
- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, abstract, p. 3320. https://doi.org/10.1103/PhysRevD.18.3320
