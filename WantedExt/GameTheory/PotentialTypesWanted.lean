/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.PotentialTypes

/-! # Wanted: ordinal, generalized ordinal and weighted potential characterizations

For a cost-minimization game with costs `cost` and a function `Φ` on strategy profiles,
Dov Monderer and Lloyd S. Shapley, *Potential Games*, Games and Economic Behavior 14(1)
(1996), 124–143, §2, define: an *ordinal potential* (a unilateral deviation strictly
lowers the deviator's cost if and only if it strictly lowers `Φ`), a *generalized
ordinal potential* (every strictly improving unilateral move strictly lowers `Φ`), and,
for positive weights `w`, a *`w`-potential* (each unilateral deviation changes the
deviator's cost by `w i` times the change in `Φ`). An exact potential is a `w`-potential
with every weight equal to `1`.

The three notions are
`MathlibExt.GameTheory.PotentialGame.IsOrdinalPotential`,
`MathlibExt.GameTheory.PotentialGame.IsGeneralizedOrdinalPotential` and
`MathlibExt.GameTheory.PotentialGame.IsWeightedPotential`, reused here, not redefined.
The wanted characterization below records that each predicate matches the page's
explicit unilateral-deviation condition, plus the unit-weight specialization, proved as
`MathlibExt.GameTheory.PotentialGame.isWeightedPotential_one_iff_isExactPotential`.

## References

* Dov Monderer and Lloyd S. Shapley, *Potential Games*, Games and Economic Behavior
  14(1) (1996), 124–143, §2 (definitions of ordinal, generalized ordinal and weighted
  potentials). Costs and strict decreases are used rather than payoffs and strict
  increases.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PotentialTypesWanted

open MathlibExt.GameTheory.PotentialGame

/-- **Ordinal, generalized ordinal and weighted potential characterizations**
(Monderer–Shapley 1996, §2). For a player type with decidable equality, real costs
`cost`, a function `Φ` on profiles and weights `w`: `Φ` is an ordinal potential for
`cost` iff every unilateral deviation lowers the deviator's cost exactly when it lowers
`Φ`; `Φ` is a generalized ordinal potential for `cost` iff every strictly improving
unilateral deviation lowers `Φ`; `Φ` is a weighted potential for `cost` with `w` iff
every weight is positive and each unilateral deviation changes the deviator's cost by
`w i` times the change in `Φ`; and `Φ` is a weighted potential with every weight `1`
iff it is an exact potential (the page states the exact-to-unit-weight direction). -/
public theorem_wanted potentialTypes_characterization
    {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (cost : ι → (∀ i, S i) → ℝ) (Φ : (∀ i, S i) → ℝ) (w : ι → ℝ) :
    (IsOrdinalPotential cost Φ ↔ ∀ s i (a : S i),
      cost i (Function.update s i a) < cost i s ↔ Φ (Function.update s i a) < Φ s) ∧
    (IsGeneralizedOrdinalPotential cost Φ ↔ ∀ s i (a : S i),
      cost i (Function.update s i a) < cost i s → Φ (Function.update s i a) < Φ s) ∧
    (IsWeightedPotential cost Φ w ↔ (∀ i, 0 < w i) ∧ ∀ s i (a : S i),
      cost i (Function.update s i a) - cost i s =
        w i * (Φ (Function.update s i a) - Φ s)) ∧
    (IsWeightedPotential cost Φ (fun _ => 1) ↔ IsExactPotential cost Φ)

end MathlibExt.GameTheory.PotentialTypesWanted
