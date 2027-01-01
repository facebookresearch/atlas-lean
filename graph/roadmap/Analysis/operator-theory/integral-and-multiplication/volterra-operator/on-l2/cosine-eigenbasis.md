# The cosine eigenbasis of the Volterra adjoint product

Let $V$ be Volterra integration on $H=L^2([0,1],dx;\mathbb C)$ and put $A=V^*V$. For $k=0,1,\ldots$ set

$$
\omega_k=(k+\tfrac12)\pi,\qquad c_k(x)=\sqrt{2}\cos(\omega_k x)\quad (0\le x\le 1).
$$

The functions $c_k$ form an orthonormal basis of $H$. The eigenvalues of $A$ are exactly the numbers $\omega_k^{-2}$, and the eigenspace for $\omega_k^{-2}$ is the complex line spanned by $c_k$.

## Depends on

- [Volterra integration on the unit interval](unit-interval-integration.md)
- [Hilbert-space adjoint](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Eigenspaces](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Hilbert bases and dense linear span](../../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md)
- [Cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md)

## Proof depends on

- [Compactness of $V$](triangle-kernel-and-compactness.md) and [the ideal of compact operators](../../../compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md)
- [Positivity and self-adjointness of $A$](adjoint-product-kernel.md) and [nonnegativity of the spectrum](../../../spectral-theory/spectrum-of-self-adjoint-operators/positive-iff-spectrum-nonneg.md)
- [The zero eigenspace of $A$](zero-eigenspace-of-the-adjoint-product.md)
- [Mixed endpoint conditions and the possible frequencies](mixed-endpoint-conditions.md)
- [The adjoint integration formula](backward-integration.md) and [integration of a derivative](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Orthogonality and completeness of the eigenspaces](../../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=78), 2018–19 course notes, §1.9, solution of E.14(4), pp. 77–78, including the normalisation, multiplicities and completeness on p. 78; §1.5, Theorem 1.41(3), pp. 49–50, and Corollary 1.42(2), p. 51.
