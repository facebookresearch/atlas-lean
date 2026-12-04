# Tensoring on the right preserves surjections

Let R be a commutative semiring and N,P,Q additive commutative monoids with R-module structures. For a surjective R-linear map g:N→P, the induced R-linear map g⊗1_Q:N⊗_RQ→P⊗_RQ is surjective. No additive inverses, flatness or finiteness assumptions are required.

## Native scope

The exact pinned declaration is `LinearMap.rTensor_surjective`. Its complete signature is:

```lean
LinearMap.rTensor_surjective.{u_1, u_3, u_4, u_5} {R : Type u_1} [CommSemiring R] {N : Type u_3} {P : Type u_4}
  (Q : Type u_5) [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid Q] [Module R N] [Module R P] [Module R Q]
  {g : N →ₗ[R] P} (hg : Function.Surjective ⇑g) : Function.Surjective ⇑(LinearMap.rTensor Q g)
```

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [LinearMap.rTensor_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean#L146), full declaration and proof, lines 145 onward. The exact compiled signature is checked against artifact e2861b4831dba90a9a91bf70b2b8a81943ad4a65da5f577f8daf7d223bb454e3.
