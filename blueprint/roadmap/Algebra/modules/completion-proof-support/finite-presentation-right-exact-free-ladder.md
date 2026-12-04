# A finite presentation gives a finite free right-exact ladder

Let R be a ring and M a finitely presented left R-module. There exist n,m∈ℕ and R-linear maps f:(Fin n→R)→M and g:(Fin m→R)→(Fin n→R) such that f is surjective and im(g)=ker(f). Both finite free ranks may be zero.

## Native scope

The exact pinned declaration is `Module.FinitePresentation.exists_fin'`. Its signature, with the quantified binder types from the source shown explicitly, is:

```lean
Module.FinitePresentation.exists_fin'.{u, u_1} (R : Type u) (M : Type u_1) [Ring R] [AddCommGroup M] [Module R M]
  [fp : Module.FinitePresentation R M] :
  ∃ (n m : ℕ) (f : (Fin n → R) →ₗ[R] M) (g : (Fin m → R) →ₗ[R] (Fin n → R)),
    Function.Surjective ⇑f ∧ Function.Exact ⇑g ⇑f
```

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [Module.FinitePresentation.exists_fin'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L96), full declaration and proof, lines 94 onward. The exact compiled signature is checked against artifact e2861b4831dba90a9a91bf70b2b8a81943ad4a65da5f577f8daf7d223bb454e3.
