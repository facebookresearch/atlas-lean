# Tensoring on the right preserves a right-exact pair

Let R be a commutative ring and let f:M→N and g:N→P be R-linear maps between R-modules. If im(f)=ker(g) and g is surjective, then for every R-module Q the pair f⊗1_Q:M⊗_RQ→N⊗_RQ and g⊗1_Q:N⊗_RQ→P⊗_RQ is exact. No flatness assumption on Q is required. Surjectivity of g is part of this theorem’s hypothesis.

## Native scope

The exact pinned declaration is `rTensor_exact`. Its complete signature is:

```lean
rTensor_exact.{u_1, u_2, u_3, u_4, u_5} {R : Type u_1} {M : Type u_2} {N : Type u_3} {P : Type u_4} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N}
  {g : N →ₗ[R] P} (Q : Type u_5) [AddCommGroup Q] [Module R Q] (hfg : Function.Exact ⇑f ⇑g)
  (hg : Function.Surjective ⇑g) : Function.Exact ⇑(LinearMap.rTensor Q f) ⇑(LinearMap.rTensor Q g)
```

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [rTensor_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean#L394), full declaration and proof, lines 393 onward. The exact compiled signature is checked against artifact e2861b4831dba90a9a91bf70b2b8a81943ad4a65da5f577f8daf7d223bb454e3.
