# Sign of the Killing form for an invariant inner product

Let $\mathfrak g$ be a finite-dimensional real Lie algebra with a positive-definite inner product satisfying

$$
\langle [x,y],z\rangle + \langle y,[x,z]\rangle = 0
\qquad (x,y,z\in\mathfrak g).
$$

The Killing form $\kappa$ of $\mathfrak g$ is negative semidefinite. More precisely, for every $x\in\mathfrak g$,

$$
\kappa(x,x)\le 0,\qquad \kappa(x,x)=0\ \Longleftrightarrow\ x\in Z(\mathfrak g),
$$

where $Z(\mathfrak g)$ is the center. In particular, equality holds everywhere if $\mathfrak g$ is abelian.

## Depends on

- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Positive-definite real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Bilinear forms invariant under a Lie ring action](bilinear-forms-invariant-under-a-lie-ring-action/statement.md), for the adjoint action
- [Killing form of a Lie algebra](../../killing-form.md)
- [Center of a Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra-center.md)

## Proof depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md) (`exists_orthonormalBasis`)
- [Diagonal inner products sum to the trace](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/trace-in-an-orthonormal-basis/diagonal-inner-products-sum-to-the-trace.md) (`LinearMap.trace_eq_sum_inner`), applied to the square of a skew-adjoint operator

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `LinearMap.BilinForm.lieInvariant` for invariance and `LieModule.traceForm` for the trace pairing of the adjoint representation.
- The sign and the equality criterion are derived here.
