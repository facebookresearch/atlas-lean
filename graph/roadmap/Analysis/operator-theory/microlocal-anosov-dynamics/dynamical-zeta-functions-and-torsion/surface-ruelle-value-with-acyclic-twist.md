# Ruelle value for an acyclic twist on a surface unit tangent bundle

Let $\Sigma$ be a closed connected oriented smooth Riemannian surface of negative
Gaussian curvature and genus $g\ge2$. On $N=S\Sigma$, its unit tangent bundle, take a
unitary representation $\rho:\pi_1(N)\to U(r)$ with flat bundle $F$ such that
$H^q(N;F)=0$ for every $q$. Let $u$ generate the subgroup carried by a circle fibre.
For the geodesic flow use the product of $\det(I-\rho(\gamma)e^{-s\ell_\gamma})$
over primitive periodic orbits $\gamma$ in $N$ of period $\ell_\gamma$.

Its meromorphic continuation $\zeta_{R,\rho}$ is regular and nonzero at $0$, and

$$
|\zeta_{R,\rho}(0)|^{-1}=T_{\mathrm{RS}}(N,F)=\tau(N,F)
=|\det(I-\rho(u))|^{2-2g}.
$$

Here $\log T_{\mathrm{RS}}=\frac12\sum_q(-1)^q q\zeta_q'(0)$ uses the spectral zeta
functions $\zeta_q$ of the positive eigenvalues on twisted $q$-forms, and $\tau$ is
the corresponding positive Reidemeister torsion. The statement includes curvature $-1$.

## Depends on

- [Unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Geodesic flows in negative curvature](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)
- [Ruelle product](ruelle-dynamical-zeta-function.md)
- [Meromorphic continuation and resonance multiplicities](meromorphic-continuation-of-ruelle-zeta-function.md)
- [Ray–Singer torsion](ray-singer-analytic-torsion.md)

## Proof depends on

- [Acyclicity detected by the circle fibre](surface-fibre-acyclicity.md)
- [Torsion identity for volume-preserving flows in dimension three](volume-preserving-ruelle-torsion.md)
- [First cohomology of the cosphere bundle](cosphere-first-cohomology.md)

## Expansion

Identify the volume and orientation data of the geodesic flow in the three-dimensional
flow theorem, as in Shen, §§6.1 and 6.4. For curvature $-1$ also
isolate the weight-dependent trace formula and functional equation for the
[twisted Selberg quotient](twisted-surface-selberg-quotient.md). For irreducible
holonomy nontrivial on the fibre, compare the value in Theorem 4.3.2(2) with the
[geodesic Euler structure calculation](geodesic-euler-structure-torsion.md).
Keep this case distinct from the assertion for every acyclic unitary twist.

## Sources

- S. Shen, [*Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*](https://webusers.imj-prg.fr/~shu.shen/publication/SurveyFried.pdf), Progress in Mathematics 338 (2021), §0.1, (1.8), Example 6.2, Theorem 6.9 and Corollary 6.10, (6.34), pp. 248–249, 253, 288 and 293.
- L. Bénard, J. Frahm and P. Spilioti, [*The twisted Ruelle zeta function on compact hyperbolic orbisurfaces and Reidemeister–Turaev torsion*](https://www.numdam.org/item/10.5802/jep.247.pdf), J. Éc. polytech. Math. 10 (2023), §§3.7 and 4.1–4.3, especially Theorem 4.3.2(2), pp. 1430–1431, for the hyperbolic irreducible case.
