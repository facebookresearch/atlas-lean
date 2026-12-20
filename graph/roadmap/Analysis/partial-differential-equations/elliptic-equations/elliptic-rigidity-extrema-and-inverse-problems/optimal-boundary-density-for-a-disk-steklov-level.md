# Which boundary densities maximize the first Steklov eigenvalue of the disk?

Let $D$ be the open unit disk and $\rho$ a smooth strictly positive real density on its boundary. Use ordinary arclength $d\theta$, so the total boundary mass is $M=\int_0^{2\pi}\rho(e^{i\theta})\,d\theta$. For a real boundary trace $f$ let $u_f$ be its harmonic extension and $\mathcal E(f)=\int_D |\nabla u_f|^2\,dx\,dy$. Define the first nonconstant weighted Steklov level by

$$
 \sigma_1(\rho)=\inf\left\{\frac{\mathcal E(f)}{\int_{\partial D}\rho f^2\,d\theta}:\ f\ne0,\ \mathcal E(f)<\infty,\ f\in L^2(\partial D),\ \int_{\partial D}\rho f\,d\theta=0\right\}.
$$

The level is positive, is attained, and satisfies $M\sigma_1(\rho)\le2\pi$. Equality holds exactly for the densities

$$
 \rho(\zeta)=\frac{M}{2\pi}\frac{1-|a|^2}{|\zeta-a|^2},\qquad |a|<1,\quad |\zeta|=1.
$$

For such a density put $F_a(z)=(z-a)/(1-\bar a z)$. The entire real first eigenspace of harmonic extensions (the extensions $u_f$ of the traces $f$ attaining $\sigma_1(\rho)$, together with $0$) is $\operatorname{span}_{\mathbb R}\{\operatorname{Re}F_a,\operatorname{Im}F_a\}$. In particular, a constant density is not the only maximizer.

## Depends on

- [Dirichlet problem on a disc](../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): the harmonic extension $u_f$ of a boundary trace.
- [Blaschke factors](../../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): $F_a$ is an automorphism of the disk.
- [Harmonic measure](../../../potential-theory/perron-method-and-harmonic-measure/is-harmonic-measure.md): the maximizing densities are $M$ times the density of harmonic measure on the unit circle seen from $a$, relative to arclength.

## Proof depends on

- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): the energy of a harmonic extension in terms of the boundary Fourier coefficients.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): Fourier coefficients of boundary traces and the existence of a minimizer.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity of the weighted mean of $F_a$ as $a$ tends to the circle.
- [No Retraction closed Ball onto sphere](../../../../Topology/not-yet-classified/brouwer/no-retraction-closed-ball-onto-sphere.md): a center $a$ for which $\operatorname{Re}F_a$ and $\operatorname{Im}F_a$ have weighted mean zero.
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): boundary traces of finite Dirichlet energy.
- [Harmonic functions composed with holomorphic maps are harmonic](../../../potential-theory/comp-analytic-at.md): the conformal change of variables for the maximizing densities.

## Expansion

A good expansion links:

- The Dirichlet energy of a harmonic extension in Fourier coefficients, $\mathcal E(f)=2\pi\sum_k|k|\,|c_k|^2$ for $f=\sum_kc_ke^{ik\theta}$; no page yet. Related: [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md) and [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md).
- Traces with bounded energy and bounded $L^2$ norm form a relatively compact set in $L^2(\partial D)$, so the infimum defining $\sigma_1(\rho)$ is attained; no page yet.
- A balancing centre: some $a\in D$ makes $\int_{\partial D}\rho F_a\,d\theta=0$; no page yet. Related: [No Retraction closed Ball onto sphere](../../../../Topology/not-yet-classified/brouwer/no-retraction-closed-ball-onto-sphere.md).
- The circle substitution $\int_0^{2\pi}g(F_a(e^{i\theta}))\,\frac{1-|a|^2}{|e^{i\theta}-a|^2}\,d\theta=\int_0^{2\pi}g(e^{i\phi})\,d\phi$; no page yet.
- Conformal invariance of the Dirichlet energy and of harmonic extensions under disk automorphisms; no page yet. Related: [Harmonic functions composed with holomorphic maps are harmonic](../../../potential-theory/comp-analytic-at.md).
- The first-variation equation $\zeta F_a'(\zeta)=\sigma_1\rho(\zeta)F_a(\zeta)$ on the circle when $\operatorname{Re} F_a$ and $\operatorname{Im} F_a$ both attain $\sigma_1$, as in the equality case $M\sigma_1=2\pi$; no page yet.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.10), printed p. 227, for the regular disk modes; §6.5.1, (6.5.1)–(6.5.3), printed p. 230, for the disk Neumann problem and the radial derivative of those modes. The main result is derived here.
