# Adjoint and empty point spectrum with three endpoint traces

On $L^2(0,L;\mathbb C)$, $0<L<\infty$, let $Au=-u''$ with domain

$$D(A)=\{u\in H^2(0,L):u(0)=u'(0)=u(L)=0\}.$$

Its Hilbert-space adjoint is the same differential expression on a larger domain:

$$A^*v=-v'',\qquad D(A^*)=\{v\in H^2(0,L):v(L)=0\}.$$

Thus $A$ is symmetric but not self-adjoint. It has no eigenvalues: no nonzero member of its domain can satisfy $-u''=\lambda u$, even with complex $\lambda$. The conclusion concerns the point spectrum, not the entire spectrum.

## Depends on

- [Completeness of Sobolev spaces on open domains](../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): use $H^2=W^{2,2}$ with the weak derivatives in the interval.
- [Sobolev trace theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): apply the trace to the function and its first derivative to interpret the endpoint conditions.
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the formal expression does not determine the Hilbert adjoint without a domain. Compactly supported smooth functions belong to the indicated domain and are dense in the ambient space.

## Proof depends on

- [Hermite interpolant in Lagrange form](../../numerical-analysis/polynomial-and-spline-interpolation/eval-hermite-interpolant.md): endpoint data for the test function can be varied independently; with the three prescribed zero traces the surviving boundary pairing tests $v(L)$ against the free derivative $u^{\prime}(L)$.
- [Global existence and uniqueness for homogeneous linear ODEs](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the homogeneous eigenvalue equation is the constant-coefficient linear system for $(u,u^{\prime})$. Both components of the initial state are zero, so uniqueness forces the zero solution.

## Expansion

Attach the one-dimensional regularity input identifying $v\in L^2$ with distributional $v\prime\prime\in L^2$ as a member of $H^2(0,L)$, and the $H^2$ interval Green identity with its four traces. These are needed to pass from the formal pairing in Ivrii, Remark 4.3.2(c), pp. 144–145, to the full adjoint-domain equality.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=154), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.3.1, Remark 4.3.2(c), pp. 144–145, on the domain with three endpoint conditions, the adjoint and absence of eigenfunctions. The Sobolev notation expresses the indicated maximal interval regularity.
