# Adjoint and empty point spectrum with three endpoint traces

On $L^2(0,L;\mathbb C)$, $0<L<\infty$, let $Au=-u''$ with domain

$$D(A)=\{u\in H^2(0,L):u(0)=u'(0)=u(L)=0\}.$$

Its Hilbert-space adjoint is the same differential expression on a larger domain:

$$A^*v=-v'',\qquad D(A^*)=\{v\in H^2(0,L):v(L)=0\}.$$

Thus $A$ is symmetric but not self-adjoint. It has no eigenvalues: no nonzero member of its domain can satisfy $-u''=\lambda u$, even with complex $\lambda$. The conclusion concerns the point spectrum, not the entire spectrum.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): here $H^2=W^{2,2}$ on the interval, with complex functions understood componentwise.
- [Sobolev trace theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): apply the trace to the function and its first derivative to interpret the endpoint conditions.
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the formal expression does not determine the Hilbert adjoint without a domain. Compactly supported smooth functions belong to the indicated domain and are dense in the ambient space.

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): restriction and smooth interior cutoffs give density of the test functions in $L^2(0,L)$.
- [Integration by parts of a primitive against a function of H¹₀(0, 1)](../../partial-differential-equations/weak-solutions-of-elliptic-equations/weak-diffusion-ibp.md): after rescaling to the unit interval, two primitives of an $L^2$ function give an $H^2$ function with that second weak derivative.
- [A function with vanishing weak third derivative on $(0,1)$ is a.e. a polynomial of degree at most $2$ on $[0,1]$](../../distributions/distributional-derivatives/ae-eq-quadratic-of-integral-mul-iterated.md): apply to the real and imaginary parts of the residual after subtracting the double primitive.
- [Green's second identity](../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md): its smooth one-dimensional case gives the boundary pairing, extended to complex functions by linearity and conjugation.
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): $H^2$ convergence and continuity of the traces of the function and its derivative extend the smooth identity to $H^2$.
- [Hermite interpolant in Lagrange form](../../numerical-analysis/polynomial-and-spline-interpolation/eval-hermite-interpolant.md): endpoint data for the test function can be varied independently; with the three prescribed zero traces the surviving boundary pairing tests $v(L)$ against the free derivative $u^{\prime}(L)$.
- [Global existence and uniqueness for homogeneous linear ODEs](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the homogeneous eigenvalue equation is the constant-coefficient linear system for $(u,u^{\prime})$. Both components of the initial state are zero, so uniqueness forces the zero solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=154), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.3.1, Remark 4.3.2(c), pp. 144–145, on the domain with three endpoint conditions, the adjoint and absence of eigenfunctions. The Sobolev notation expresses the indicated maximal interval regularity.
