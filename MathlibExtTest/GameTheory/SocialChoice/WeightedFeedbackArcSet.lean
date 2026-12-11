/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.WeightedFeedbackArcSet
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for weighted feedback arc set on tournaments

* For the transitive tournament on three vertices, the order that agrees with every arc has cost
  `0`, so it is optimal.
* For the cyclic tournament on three vertices, every strict total order has cost at least `1`.
* For a single ranking, the ranking has cost `0` for its Kemeny–Young instance, so it is optimal.
* The two Kemeny–Young weights of a pair of distinct vertices sum to `1`.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.WeightedFeedbackArcSet

open MathlibExt.Order MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.SocialChoice.WeightedFeedbackArcSet

private def ltOrder : StrictTotalOrder (Fin 3) :=
  StrictTotalOrder.mk (· < ·) (fun a => lt_irrefl a) (fun h1 h2 => lt_trans h1 h2)
    (fun h => lt_or_gt_of_ne h)

private theorem transitive_tournament :
    ∀ x y : Fin 3, x ≠ y → ((x < y) ↔ ¬(y < x)) :=
  fun _ _ h => ⟨fun h' => not_lt.2 h'.le, fun h' => lt_of_le_of_ne (not_lt.1 h') h⟩

example :
    (WeightedFASInstance.ofTournament (fun x y : Fin 3 => x < y) transitive_tournament).IsOptimal
      ltOrder := by
  refine WeightedFASInstance.isOptimal_of_cost_eq_zero ?_
  simp only [WeightedFASInstance.cost, WeightedFASInstance.ofTournament, ltOrder,
    Fin.sum_univ_three]
  norm_num

-- The cyclic tournament `0 → 1 → 2 → 0`.
private def cyc : Fin 3 → Fin 3 → Prop := fun x y => y = x + 1

private theorem cyc_tournament : ∀ x y : Fin 3, x ≠ y → (cyc x y ↔ ¬cyc y x) := by
  unfold cyc
  decide

example (r : StrictTotalOrder (Fin 3)) :
    1 ≤ (WeightedFASInstance.ofTournament cyc cyc_tournament).cost r := by
  have hw : ∀ x y : Fin 3, cyc x y → r.lt y x →
      1 ≤ (WeightedFASInstance.ofTournament cyc cyc_tournament).cost r := fun x y h h' => by
    have := (WeightedFASInstance.ofTournament cyc cyc_tournament).w_le_cost r h'
    simpa [WeightedFASInstance.ofTournament, h] using this
  by_cases h01 : r.lt 1 0
  · exact hw 0 1 (by unfold cyc; decide) h01
  by_cases h12 : r.lt 2 1
  · exact hw 1 2 (by unfold cyc; decide) h12
  by_cases h20 : r.lt 0 2
  · exact hw 2 0 (by unfold cyc; decide) h20
  have a := (r.total (by decide : (0 : Fin 3) ≠ 1)).resolve_right h01
  have b := (r.total (by decide : (1 : Fin 3) ≠ 2)).resolve_right h12
  have c := (r.total (by decide : (2 : Fin 3) ≠ 0)).resolve_right h20
  exact absurd (r.trans (r.trans a b) c) (r.irrefl 0)

example : (WeightedFASInstance.kemenyYoung ![ltOrder]).cost ltOrder = 0 := by
  rw [WeightedFASInstance.kemenyYoung_cost]
  simp [kemenyScore, kendallTau_self]

example : (WeightedFASInstance.kemenyYoung ![ltOrder]).IsOptimal ltOrder :=
  WeightedFASInstance.isOptimal_of_cost_eq_zero (by
    rw [WeightedFASInstance.kemenyYoung_cost]
    simp [kemenyScore, kendallTau_self])

example {m : ℕ} [NeZero m] (π : Fin m → StrictTotalOrder (Fin 3)) {x y : Fin 3} (h : x ≠ y) :
    (WeightedFASInstance.kemenyYoung π).w x y + (WeightedFASInstance.kemenyYoung π).w y x = 1 :=
  le_antisymm ((WeightedFASInstance.kemenyYoung π).upper x y h)
    ((WeightedFASInstance.kemenyYoung π).lower x y h)

end MathlibExtTest.GameTheory.SocialChoice.WeightedFeedbackArcSet
