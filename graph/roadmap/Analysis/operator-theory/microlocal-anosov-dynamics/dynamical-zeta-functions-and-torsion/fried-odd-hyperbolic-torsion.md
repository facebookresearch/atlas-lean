# Fried’s torsion formula in odd hyperbolic dimension

Let $Y=\Gamma\backslash\mathbb H^{2m+1}$ be a closed oriented hyperbolic manifold of
curvature $-1$, where $m\ge1$. Let $\rho:\pi_1(Y)\to U(r)$ be a finite-dimensional
unitary representation with $H^q(Y;E_\rho)=0$ in every degree for its flat bundle
$E_\rho$. Write $\pi:SY\to Y$ for the unit tangent bundle projection.

Take $\zeta_{R,\rho}$ to be the meromorphic continuation of the product of
$\det(I-\rho(\gamma)e^{-s\ell_\gamma})$ over primitive oriented closed geodesics
$\gamma$ in $Y$ of length $\ell_\gamma$. It is holomorphic and nonzero at zero, with

$$
\zeta_{R,\rho}(0)=|\zeta_{R,\rho}(0)|=T_{\mathrm{RS}}(Y,E_\rho)^2
=\tau(Y,E_\rho)^2=T_{\mathrm{RS}}(SY,\pi^*E_\rho).
$$

Here $T_{\mathrm{RS}}$ uses $\log T_{\mathrm{RS}}=\frac12\sum_q(-1)^q q\zeta_q'(0)$
for the spectral zeta functions $\zeta_q$ of the twisted Hodge Laplacians with zero
modes omitted. Use the corresponding positive Reidemeister torsion $\tau$.

## Depends on

- [Unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Geodesic flows in negative curvature](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)
- [Ruelle product](ruelle-dynamical-zeta-function.md)
- [Meromorphic continuation and resonance multiplicities](meromorphic-continuation-of-ruelle-zeta-function.md)
- [Ray–Singer torsion](ray-singer-analytic-torsion.md)

## Proof depends on

- [Alternating Selberg product for odd hyperbolic manifolds](odd-hyperbolic-ruelle-factorization.md)
- [Graded determinant of a twisted hyperbolic Selberg factor](hyperbolic-selberg-graded-determinant.md)

## Expansion

Separate the identification of the Casimir operator on $\Lambda^q\mathfrak p^*$
with the twisted Hodge Laplacian and the resulting comparison of the graded
determinants of the exterior-power lifts with $T_{\mathrm{RS}}(Y,E_\rho)^2$
(Shen, (5.52) and (5.97)–(5.102)) from the torsion of the sphere bundle $SY\to Y$,
obtained from the Gysin sequence and the fibration formula (Proposition 5.2 and
Theorem 1.9).

## Sources

- S. Shen, [*Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*](https://webusers.imj-prg.fr/~shu.shen/publication/SurveyFried.pdf), Progress in Mathematics 338 (2021), §0.1, p. 249, (1.8), Theorem 1.9, p. 255, Proposition 5.2, p. 268, (5.52), p. 276, Theorem 5.9, (5.45), §5.7, (5.89)–(5.102), and Example 6.2, (6.6).
