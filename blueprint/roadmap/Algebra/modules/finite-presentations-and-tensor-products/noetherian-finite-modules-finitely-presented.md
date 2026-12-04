# Finite modules over a Noetherian ring are finitely presented

Let R be a ring and M an additive commutative group with a left R-module structure. If R is left Noetherian and M is finitely generated over R, then M is finitely presented. Commutativity of R is not required.

## Native scope

The exact pinned declaration is `Module.finitePresentation_of_finite`. Its complete signature is:

```lean
Module.finitePresentation_of_finite.{u_1, u_2} (R : Type u_1) (M : Type u_2) [Ring R] [AddCommGroup M] [Module R M]
  [IsNoetherianRing R] [h : Module.Finite R M] : Module.FinitePresentation R M
```

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [Module.finitePresentation_of_finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L119), full declaration and proof, lines 119 onward. The exact compiled signature is checked against artifact e2861b4831dba90a9a91bf70b2b8a81943ad4a65da5f577f8daf7d223bb454e3.
