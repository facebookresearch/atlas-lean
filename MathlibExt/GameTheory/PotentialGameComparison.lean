/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame

/-!
# Exact potentials and unilateral profile comparisons

For real-valued costs, exactness can be checked on pairs of profiles agreeing off the
compared player, rather than on an explicit update. This uses decidable equality of players
and needs no finiteness or nonemptiness assumptions.

## References

* Dov Monderer and Lloyd S. Shapley, *Potential Games*, Games and Economic Behavior 14
  (1996), 124–143, §2, equation (2.2) with all weights equal to one (pp. 127–128).
-/

public section

namespace MathlibExt.GameTheory.PotentialGame

/-- **Exactness on unilateral pairs.** For a player type with decidable equality,
`Φ` is an exact potential for the real costs `cost` if and only if, whenever profiles
`s` and `t` agree at every player other than `i`, the change `cost i t - cost i s`
equals `Φ t - Φ s`. The pair may include two identical profiles. -/
theorem isExactPotential_iff_forall_eq_off {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    {cost : ι → (∀ i, S i) → ℝ} {Φ : (∀ i, S i) → ℝ} :
    IsExactPotential cost Φ ↔
      ∀ i s t, (∀ j, j ≠ i → s j = t j) → cost i t - cost i s = Φ t - Φ s := by
  constructor
  · intro h i s t hst
    have ht : Function.update s i (t i) = t := Function.update_eq_iff.mpr ⟨rfl, hst⟩
    simpa only [ht] using h s i (t i)
  · intro h s i a
    exact h i s (Function.update s i a) fun j hj => (Function.update_of_ne hj a s).symm

end MathlibExt.GameTheory.PotentialGame
