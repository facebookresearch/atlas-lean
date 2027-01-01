# The center is the orthogonal complement of the derived ideal

Let $\mathfrak g$ be a finite-dimensional real Lie algebra with a positive-definite inner product satisfying

$$
\langle [x,y],z\rangle + \langle y,[x,z]\rangle = 0
\qquad (x,y,z\in\mathfrak g).
$$

Write $\mathfrak s=[\mathfrak g,\mathfrak g]$ for the ideal spanned by all brackets. The center of $\mathfrak g$ is exactly the orthogonal complement of $\mathfrak s$:

$$
Z(\mathfrak g)=\mathfrak s^\perp
=\{v\in\mathfrak g : \langle w,v\rangle=0\text{ for all }w\in\mathfrak s\}.
$$

## Depends on

- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Positive-definite real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Bilinear forms invariant under a Lie ring action](bilinear-forms-invariant-under-a-lie-ring-action/statement.md), for the adjoint action
- [Center of a Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra-center.md)
- [Solvable Lie algebra](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md), for the first step of the derived series
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md), in finite dimension

## Proof depends on

None.

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `LinearMap.BilinForm.lieInvariant`, `LieAlgebra.center` and `LieAlgebra.derivedSeries` for the conventions on invariance, the center and the derived ideal.
- The identification of the orthogonal complement is derived here.
