# Marked domains from arclength harmonic measure

A boundary record consists of a perimeter $L>0$ and a positive smooth $L$-periodic density $p(s)$ with $\int_0^L p(s)\,ds=1$. The label $s$ is **positively oriented Euclidean arclength from a marked boundary point**, not conformal angle. The measure to be matched is harmonic measure at a marked interior pole $a$.

Work in the following class: the domain is $f(\mathbb D)$ for a conformal map $f$ which is smooth on the closed disc, has $f'\ne0$ there, and maps the boundary circle injectively onto the Jordan boundary of the domain. Normalize the source coordinate so $f(0)=a$ and $f(1)$ is the boundary mark. No boundary extension theorem about arbitrary domains is needed. In this class the record determines both marks and the domain up to translation and rotation, with the following necessary and sufficient test for existence.

**Reconstruction.** Form $t(s)=2\pi\int_0^s p(v)\,dv$, let $s(t)$ be its increasing inverse on the periodic lifts, and put

$$g(t)=s'(t)=\frac{1}{2\pi p(s(t))},\qquad u(t)=\log g(t),\qquad u_k=\frac1{2\pi}\int_0^{2\pi}u(t)e^{-ikt}\,dt.$$

Define a normalized holomorphic primitive and its candidate boundary curve by

$$H(z)=u_0+2\sum_{k\ge1}u_k z^k,\quad F(z)=\int_0^z e^{H(w)}\,dw,\quad \Gamma(t)=F(e^{it}).$$

The record is realizable **if and only if $\Gamma$ is injective modulo $2\pi$**. When it is, the reconstructed domain is $F(\mathbb D)$, the pole is $0$ and the boundary mark is $F(1)$. The normalization $F'(0)>0$ fixes rotation. Positivity and normalization of $p$ alone do not guarantee realizability.

**Curvature test.** Define $|D|u=\sum_{k\in\mathbb Z}|k|u_k e^{ikt}$. In a realization the signed curvature in positive boundary orientation is

$$\kappa(s(t))=\frac{1+|D|u(t)}{g(t)}.$$

Even without first checking injectivity, a record is realizable by a **convex** domain if and only if $1+|D|u\ge0$ everywhere. The non-strict inequality allows straight boundary segments.

**A second pole.** On a realizable record suppose $q(s)$ is another positive smooth density on the *same* marked arclength labels, of total mass one. It is harmonic measure of an interior point of the same domain exactly when there exist real $A,B,C$ such that

$$\frac{p(s(t))}{q(s(t))}=A+B\cos t+C\sin t,\qquad A\ge1,\qquad A^2-B^2-C^2=1.$$

The pole is unique. In the normalized reconstruction it is $F(\zeta)$ with $\zeta=-(B+iC)/(1+A)$. Its hyperbolic distance from the first pole, for curvature $-1$, is $\operatorname{arcosh} A$. In particular a constant ratio forces the same pole, not an unobservable displacement.

## Depends on

- [Harmonic measure](is-harmonic-measure.md): the measure the record matches.
- [Jordan Curve](../../../Topology/not-yet-classified/jordan-curve-separation.md): the Jordan boundary, and the bounded domain a simple $\Gamma$ encloses.
- [Signed curvature](../../../Geometry/differential-geometry/curves-and-surfaces/plane-and-space-curves/hopf-s-umlaufsatz/signed-curvature.md): the curvature in the curvature test.

## Proof depends on

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): harmonic extensions of continuous data on the circle.
- [Herglotz Integral](../poisson-integral-formula-on-a-disc/herglotz-integral.md): $H$ as the holomorphic integral whose real part is the Poisson integral of $u$.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md): harmonic functions with the same boundary values agree.
- [Upper Perron solution](upper-perron-solution.md): the value that harmonic measure represents.
- [Superharmonic functions](is-superharmonic-on.md): the comparison principle for the Perron class.
- [Argument principle on a closed disc](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-closed-ball-general.md): zero counts inside smaller discs.
- [Open mapping theorem for Riemann surfaces](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md): images of open sets under $F$ are open.

## Expansion

- Split into a page for the reconstruction and rigidity theorem and separate pages, each depending on it, for the realizability test, the curvature formula with the convexity test, and the second-pole criterion.
- The disc Poisson integral formula at an arbitrary point (Ivrii, §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229).
- The boundary form of the argument principle: for $F$ holomorphic on the disc and continuous up to the circle, zeros of $F-w$ counted by the winding number of $F$ on the circle.
- The upper Perron solution equals a classical solution that is continuous up to the boundary.
- Rapid decay of the Fourier coefficients of a smooth periodic function, and absolute convergence of its Fourier series to it.
- The hyperbolic metric $2|dz|/(1-|z|^2)$ of the disc, its distance from the centre $2\operatorname{artanh}|z|$, and its transport by conformal maps.
- Separation of a point from an open convex set in the plane.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disc Poisson kernel. Computing the value at the center as the angular mean of boundary values is posed as an exercise in Exercise 6.4.1, (6.4.15), printed p. 229. The main result is derived here.
