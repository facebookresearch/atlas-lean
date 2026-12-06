/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedConsecutiveOddPower

/-! # Consecutive nonzero-square sums modulo three and twenty-seven -/

open MetaMathlibExt

example : weightedConsecutiveConstant 27 (squareSet 27) ≤ 3 :=
  weightedConsecutiveConstant_squareSet_oddPrimePower_le_three 3 3 (by decide) ⟨1, rfl⟩ ⟨1, rfl⟩

example : ¬ HasConsecutiveWeightedZeroSumSubseq (squareSet 3) (fun _ : Fin 2 => (1 : ZMod 3)) := by
  have hsq : ∀ a b : ZMod 3, a ≠ 0 → a = b ^ 2 → a = 1 := by decide
  have hblock : ∀ s t : Fin 2, s ≤ t → (∑ _i ∈ Finset.Icc s t, (1 : ZMod 3)) ≠ 0 := by decide
  intro h
  obtain ⟨s, t, hst, a, ha, hz⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp h
  apply hblock s t hst
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hz
  obtain ⟨hne, b, hb⟩ := mem_squareSet_iff.mp (ha i hi)
  simp [hsq _ _ hne hb]
