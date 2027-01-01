# Real Lie algebras with an invariant inner product

Let $\mathfrak g$ be a finite-dimensional real Lie algebra with a positive-definite inner product satisfying

$$
\langle [x,y],z\rangle + \langle y,[x,z]\rangle = 0
\qquad (x,y,z\in\mathfrak g).
$$

Write $\mathfrak z$ for the center and $\mathfrak s=[\mathfrak g,\mathfrak g]$ for the span of the brackets. Then

$$
\mathfrak g=\mathfrak z\oplus\mathfrak s
$$

is an orthogonal direct sum of Lie ideals for the given inner product. The first summand is abelian. The second has negative definite Killing form: its own Killing form $\kappa_{\mathfrak s}$ satisfies $\kappa_{\mathfrak s}(x,x)<0$ for every nonzero $x\in\mathfrak s$. The only abelian ideal of $\mathfrak s$ is zero. Either summand may vanish, and the strict inequality is vacuous when $\mathfrak s=0$.

## Depends on

- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Positive-definite real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Bilinear forms invariant under a Lie ring action](bilinear-forms-invariant-under-a-lie-ring-action/statement.md), for the adjoint action
- [Ideal of a Lie algebra](../../lie-algebra-ideal.md)
- [Center of a Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra-center.md)
- [Solvable Lie algebra](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md), for the first step of the derived series
- [Killing form of a Lie algebra](../../killing-form.md)

## Proof depends on

- [The center is the orthogonal complement of the derived ideal](center-and-derived-ideal.md)
- [Dimension of the orthogonal complement in a finite-dimensional real or complex inner product space](../../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md) (`Submodule.finrank_add_finrank_orthogonal`)
- [Sign of the Killing form for an invariant inner product](sign-of-the-killing-form.md)
- [The Killing form of an ideal is the restriction of the Killing form](killing-form-of-an-ideal.md) (`LieIdeal.killingForm_eq`)

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `LinearMap.BilinForm.lieInvariant` for invariance and `LieAlgebra.derivedSeries` for the derived ideal.
- This is a known decomposition. Its formulation and proof are derived here.
