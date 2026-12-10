# Temple’s inequality for an isolated eigenvalue

Let $A$ be a self-adjoint operator on a separable complex Hilbert space $H$. Take a unit vector $u$ in the operator domain $D(A)$, write $s=\langle u,Au\rangle$, and let $r=Au-su$ be its residual. Suppose $a<s<b$ for real numbers $a,b$, and suppose that an eigenvalue $e$ is the only point of the spectrum of $A$ in $(a,b)$. Then

$$s-\frac{\|r\|^2}{b-s}\;\le\;e\;\le\;s+\frac{\|r\|^2}{s-a}.$$

## Depends on

- [Spectrum and eigenvalues of a closed operator](spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](spectral-form-domain-of-a-self-adjoint-operator.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md)

## Expansion

Attach the concentration of the spectral measure on the spectrum (Teschl, §3.1, Corollary 3.8, (3.56), p. 110) used in the positivity argument of Theorem 4.16.

## Related topics

- [Kato–Temple inequality](../../../numerical-analysis/eigenvalue-error-bounds/kato-temple-inequality.md) — the Hermitian matrix case.
- [Rayleigh form of an operator](../courant-fischer-min-max-theorem/rayleigh-form.md) — the corresponding expectation for an everywhere-defined operator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §4.5, Theorem 4.16, (4.48)–(4.49) and proof, p. 142. The standing separability convention is in §1.2, p. 48.
