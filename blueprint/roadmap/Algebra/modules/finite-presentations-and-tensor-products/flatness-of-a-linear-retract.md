# A linear retract of a flat module is flat

Let R be a commutative semiring and M,N additive commutative monoids with R-module structures. If M is flat over R and i:N→M, r:M→N are R-linear maps with r∘i=id_N, then N is flat over R. No freeness or finiteness assumption is imposed.

## Native scope

The exact pinned declaration is `Module.Flat.of_retract`. Its complete signature is:

```lean
Module.Flat.of_retract.{u, v, u_1} {R : Type u} {M : Type v} {N : Type u_1} [CommSemiring R] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N] [f : Module.Flat R M] (i : N →ₗ[R] M) (r : M →ₗ[R] N)
  (h : r ∘ₗ i = LinearMap.id) : Module.Flat R N
```

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [Module.Flat.of_retract](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Basic.lean#L173), full declaration and proof, lines 172 onward. The exact compiled signature is checked against artifact e2861b4831dba90a9a91bf70b2b8a81943ad4a65da5f577f8daf7d223bb454e3.
