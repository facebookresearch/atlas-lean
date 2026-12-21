# Adjoint of the interval Laplacian with three endpoint traces

On $L^2(0,L;\mathbb C)$, $0<L<\infty$, let $Au=-u''$ with domain

$$D(A)=\{u\in H^2(0,L):u(0)=u'(0)=u(L)=0\}.$$

Its Hilbert-space adjoint is the same differential expression on a larger domain:

$$A^*v=-v'',\qquad D(A^*)=\{v\in H^2(0,L):v(L)=0\}.$$

The inclusion $D(A)\subset D(A^*)$ and agreement of the actions on $D(A)$ give symmetry. The inclusion is proper: $v(x)=L-x$ satisfies the adjoint boundary condition but not the conditions for $A$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): here $H^2=W^{2,2}$ on the interval, with complex functions understood componentwise.
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): apply the trace to the function and its first derivative to interpret the endpoint conditions.
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the formal expression does not determine the Hilbert adjoint without a domain. Compactly supported smooth functions belong to the indicated domain and are dense in the ambient space.

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): restriction and smooth interior cutoffs give density of the test functions in $L^2(0,L)$.
- [Integration by parts of a primitive against a function of H¹₀(0, 1)](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-diffusion-ibp.md): after rescaling to the unit interval, two primitives of an $L^2$ function give an $H^2$ function with that second weak derivative.
- [A function with vanishing weak third derivative on $(0,1)$ is a.e. a polynomial of degree at most $2$ on $[0,1]$](../../../distributions/distributional-derivatives/ae-eq-quadratic-of-integral-mul-iterated.md): apply to the real and imaginary parts of the residual after subtracting the double primitive.
- [Green's second identity](../../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md): its smooth one-dimensional case gives the boundary pairing, extended to complex functions by linearity and conjugation.
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): $H^2$ convergence and continuity of the traces of the function and its derivative extend the smooth identity to $H^2$.

## Remarks

The source's claims beyond the statement above. Ivrii, Remark 4.3.2(c), pp. 144–145, also gives absence of eigenvalues; see [The range of the interval Laplacian with three endpoint conditions](../../linear-systems-and-fundamental-matrices/duhamel-s-formula/range-of-the-overdetermined-interval-laplacian.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=154), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.3.1, Remark 4.3.2(c), pp. 144–145, on the domain with three endpoint conditions, the adjoint and absence of eigenfunctions. The Sobolev notation expresses the indicated maximal interval regularity.
