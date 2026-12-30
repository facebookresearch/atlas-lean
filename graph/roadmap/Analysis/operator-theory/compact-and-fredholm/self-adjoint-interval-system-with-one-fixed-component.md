# A self-adjoint interval system with one fixed endpoint component

For real $a$ with $a^2<1$, let $M=\begin{pmatrix}0&1\\1&2a\end{pmatrix}$. In $L^2((0,\pi);\mathbb C^2)$ consider the first-order operator

$$T U=iM U',\qquad D(T)=\{U=(v,w)^{\mathsf T}\in H^1((0,\pi);\mathbb C^2):w(0)=w(\pi)=0\}.$$

There is no endpoint condition on $v$. Then $T$ is self-adjoint, its spectrum is real and discrete, and its eigenfunctions can be chosen to form an orthonormal basis of the two-component Hilbert space. The endpoint conditions are on the second component at both ends; they are not zero-value conditions on the entire vector.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality of the operator and adjoint domains, not just symmetry on test vectors.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): rescale the one-dimensional Sobolev representatives to this interval and apply the characterization to real and imaginary parts: the second component has zero endpoint traces and the first need not.
- [Sobolev space $H^1(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): with $U=(0,\pi)$, a vector in $H^1((0,\pi);\mathbb C^2)$ has the real and imaginary parts of both components in $H^1(0,\pi)$.
- [Spectrum and eigenvalues of a closed operator](../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the spectrum and the eigenvalues of the unbounded operator $T$.

## Proof depends on

- [Weak partial derivative on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md): in an adjoint-domain verification compactly supported tests identify a square-integrable weak derivative, since the constant coefficient matrix is invertible.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate the derivative of the endpoint pairing componentwise; independent endpoint values of the free component test the two traces of the adjoint vector.
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): the graph norm controls the full first Sobolev norm because the matrix is invertible. Thus the bounded nonreal resolvent into the graph domain is compact when viewed in the ambient space.
- [Spectral theorem for compact normal operators](../spectral-theory/compact-normal-hilbert-basis.md): apply the compact normal spectral theorem to the resolvent of the self-adjoint operator. Its nonzero eigenspaces are eigenspaces of the original operator; the resolvent has zero kernel.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=252), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.B, Example 6.B.1, (6.B.6)–(6.B.8) and the following paragraph, pp. 242–243. Ivrii states self-adjointness, discreteness and completeness for the displayed first-order operator, without its proof. The domain above is the componentwise Sobolev realization of the stated conditions. No numerical frequency formula from (6.B.10) is used.
