# The two adjoint products and their zero modes

Let $A$ be densely defined and closed on a separable complex Hilbert space $H$. Form $H_0=A^*A$ and $H_1=AA^*$ on their natural composition domains: $u\in D(A)$ with $Au\in D(A^*)$, and $v\in D(A^*)$ with $A^*v\in D(A)$, respectively. Both products are nonnegative self-adjoint operators. Their nullspaces are

$$\ker H_0=\ker A,\qquad \ker H_1=\ker A^*.$$

These are separate identities; they do not identify the two nullspaces with each other.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md)
- [Closedness of a partial linear map](../closed-partial-linear-map.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md)
- [Polar decomposition of a closed densely defined operator](../../spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): apply the nonnegative-product and norm identities to the closed operator and its adjoint; the latter is densely defined and its adjoint is the original closed operator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=226), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.4, paragraph immediately before Theorem 8.6, p. 214, stating self-adjointness and both kernel identities; §4.3, (4.30)–(4.32), pp. 138–139; §2.2, natural product domain after (2.14), p. 66; §1.2, separability convention, p. 48. See also §2.2, Lemma 2.4(i–ii) and proof, pp. 73–74.
- Pinned Mathlib proves the [two kernel identities for bounded, everywhere-defined Hilbert operators](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L228-L234). These are bounded analogues for real or complex scalars between two Hilbert spaces, rather than specializations of the single-space closed-operator theorem.
