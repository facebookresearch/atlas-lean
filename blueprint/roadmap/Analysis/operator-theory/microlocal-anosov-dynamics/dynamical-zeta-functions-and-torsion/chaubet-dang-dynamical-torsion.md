# Chaubet–Dang dynamical torsion for contact Anosov flows

For smooth contact Anosov flows on closed oriented odd-dimensional manifolds with acyclic flat unitary bundles, the Chaubet–Dang dynamical torsion is invariant under smooth contact Anosov deformations and has locally constant ratio with the Turaev torsion; in dimension $3$ under a no-zero-resonance assumption, Dang–Guillarmou–Rivière–Shen identify $|\zeta_{R,\rho}(0)|^{-1}$ with the Ray–Singer torsion.

Let $N$ be a closed oriented smooth manifold of odd dimension $2m + 1 \ge 3$, let $\rho : \pi_1(N) \to U(r)$ be an **acyclic** unitary representation ($H^*(N; E_\rho) = 0$) defining a flat Hermitian bundle $E_\rho \to N$, and let $(X_\tau)_{\tau \in [0, 1]}$ be a smooth one-parameter family of smooth contact Anosov Reeb vector fields associated to smooth contact forms $(\alpha_\tau)_{\tau \in [0, 1]}$.

**Theorem (Dang–Guillarmou–Rivière–Shen; Chaubet–Dang).**

**Deformation invariance in dimension $3$ (Dang–Guillarmou–Rivière–Shen 2020).** Suppose $\dim N = 3$ (so $\dim E_s = 1$), $E_\rho$ is acyclic, and for each $\tau \in [0, 1]$ the twisted generator $-i \mathcal{L}_{X_\tau}$ has no Pollicott–Ruelle resonance at $\lambda = 0$ on $\mathcal{E}_0^k \otimes E_\rho$ ($k = 0, 1, 2$). Then $\zeta_{R,\rho}(s; X_\tau)$ is regular and nonzero at $s = 0$, and $|\zeta_{R,\rho}(0; X_\tau)|^{-1}$ is constant in $\tau$. In particular, whenever the initial contact Anosov $3$-flow $X_0$ satisfies $|\zeta_{R,\rho}(0; X_0)|^{-1} = T_{\mathrm{RS}}(N, E_\rho)$ (for example, the geodesic flow of a compact hyperbolic surface on $N = SM$ with an acyclic representation having no twisted zero resonance), every $X_1$ connected to $X_0$ along such a non-resonant smooth contact Anosov path satisfies

$$
\bigl|\zeta_{R,\rho}(0; X_1)\bigr|^{-1} = T_{\mathrm{RS}}(N, E_\rho) = \tau(N, E_\rho).
$$

**Dynamical torsion for contact Anosov flows in any odd dimension (Chaubet–Dang 2024).** In any odd dimension $2m + 1 \ge 3$, for any smooth contact Anosov flow $(X, \alpha)$ on $N$ and any **acyclic** flat unitary bundle $E_\rho$ ($H^*(N; E_\rho) = 0$, while allowing non-empty $\lambda = 0$ Pollicott–Ruelle resonant spaces), the **Chaubet–Dang dynamical torsion** $\tau_{\mathrm{dyn}}(X, \rho)$ — built from the leading coefficient of $\zeta_{R,\rho}(s)$ at $s = 0$ together with the torsion of the finite-dimensional $\lambda = 0$ Pollicott–Ruelle resonant de Rham complex — is invariant under smooth deformations of the contact Anosov flow $(X_\tau, \alpha_\tau)$, and its ratio in absolute value with the Turaev torsion is locally constant on the space of acyclic unitary representations $\rho$.

## Expansion

A complete expansion of these theorems should break down into:

- **Pollicott–Ruelle de Rham complex at $\lambda = 0$:** construct the finite-dimensional subcomplex of twisted resonant $k$-forms with wavefront set in $E_u^*$ and verify its quasi-isomorphism to twisted de Rham cohomology $H^*(N; E_\rho)$ via the resolvent homotopy at $0$.
- **First-variation formula for regularized flat traces:** differentiate the regularized flat trace of $(X_\tau + s)^{-1}$ with respect to $\tau$ and express the variation of the leading zeta coefficient and resonant-complex torsion via the Schwartz kernel of the $0$-resolvent.
- **Contact cancellation and topological ratio:** exploit the contact structure ($\iota_{X_\tau} d\alpha_\tau = 0$, $\alpha_\tau \wedge (d\alpha_\tau)^m \neq 0$) to prove exact vanishing of the $\tau$-derivative of $\tau_{\mathrm{dyn}}(X_\tau, \rho)$ and local constancy of its ratio with the Turaev torsion in $\rho$.

## Depends on

- [Contact Anosov flow](../anosov-and-contact-flows/contact-anosov-flow.md)
- [Meromorphic continuation of the Ruelle zeta function](meromorphic-continuation-of-ruelle-zeta-function.md)
- [Ray–Singer analytic torsion](ray-singer-analytic-torsion.md)
- [Fried's theorem on Ruelle zeta values and analytic torsion](fried-theorem-hyperbolic-manifolds-and-surfaces.md)

## Proof depends on

- [Meromorphic continuation of the Ruelle zeta function](meromorphic-continuation-of-ruelle-zeta-function.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)
- [Fried's theorem on Ruelle zeta values and analytic torsion](fried-theorem-hyperbolic-manifolds-and-surfaces.md)

## Sources

- Y. Chaubet and N. V. Dang, *Dynamical torsion for contact Anosov flows*, Anal. PDE 17 (2024), no. 8, 2619–2681, Theorem 1.1 and Corollary 1.2, [DOI: 10.2140/apde.2024.17.2619](https://doi.org/10.2140/apde.2024.17.2619).
- N. V. Dang, C. Guillarmou, G. Rivière, and S. Shen, *The Fried conjecture in small dimensions*, Invent. Math. 220 (2020), no. 2, 525–579, Theorem 1.1, [DOI: 10.1007/s00222-019-00935-9](https://doi.org/10.1007/s00222-019-00935-9).
- M. Cekić, B. Delarue, S. Dyatlov, and G. P. Paternain, *The Ruelle zeta function at zero for nearly hyperbolic 3-manifolds*, Invent. Math. 229 (2022), no. 1, 303–394, [DOI: 10.1007/s00222-022-01108-x](https://doi.org/10.1007/s00222-022-01108-x).
