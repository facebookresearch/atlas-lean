# Inner products of pure tensors

For inner product spaces $E,F$ over a real- or complex-like field and vectors $x,x′∈E$, $y,y′∈F$, the inner product of $x⊗y$ and $x′⊗y′$ on the tensor product is $⟪x,x′⟫⟪y,y′⟫$.

## Idea

In particular, orthogonality in either factor makes the pure tensors orthogonal. Bilinearity of the tensor construction and sesquilinearity of the pairing then control finite sums.

## Statements

- [The inner product on two pure tensors](the-inner-product-on-two-pure-tensors.md) (`TensorProduct.inner_tmul`)

## In Mathlib

- [`InnerProductSpace.canonicalCovariantTensor_eq_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/CanonicalTensor.lean#L45 "InnerProductSpace.canonicalCovariantTensor_eq_sum") — the canonical tensor expressed in an orthonormal basis (`Mathlib/Analysis/InnerProductSpace/CanonicalTensor`).
