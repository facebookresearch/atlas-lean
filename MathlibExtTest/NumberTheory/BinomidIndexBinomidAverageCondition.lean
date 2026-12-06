/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomidIndexBinomidAverageCondition

namespace MathlibExtTest.NumberTheory.BinomidIndexBinomidAverageCondition

open MetaMathlibExt

/-- The zero sequence satisfies the Average Condition through its lex-minimality. -/
example : BinomidAverageCondition (fun _ => 0) :=
  IsLexMinimalExtension.binomidAverageCondition ⟨0, isLexMinimalExtensionOf_zero 0⟩

/-- The upper average of the zero sequence is zero, as witnessed by its lex-minimality. -/
example : binomidUpperAverage (fun _ => 0) = 0 := by
  obtain ⟨i, _, heq⟩ :=
    IsLexMinimalExtension.binomidAverageCondition ⟨0, isLexMinimalExtensionOf_zero 0⟩
  have havg : binomidAverage (fun _ => 0) i = 0 := by simp [binomidAverage]
  rw [heq, havg]
  norm_cast

/-- The constant-one sequence is the lex-minimal extension of its first entry: in a binomid
index `γ`, the case `k = 1` gives `γ 0 ≤ γ i` for every `i`, so `γ 0 = 1` forces every entry of
`γ` to be at least `1`. -/
theorem isLexMinimalExtensionOf_one : IsLexMinimalExtensionOf (fun _ => 1) 1 := by
  refine ⟨isBinomidIndex_const 1, fun γ hγ hpre => ?_⟩
  have h0 : γ 0 = 1 := hpre 0 Nat.one_pos
  have hge : ∀ i, 1 ≤ γ i := fun i => by
    have h := hγ 1 (i + 1) (by omega)
    simpa [h0] using h
  classical
  by_cases h : ∃ i, γ i ≠ 1
  · right
    refine ⟨Nat.find h, fun i hi => ?_, ?_⟩
    · have := Nat.find_min h hi
      simp only [ne_eq, not_not] at this
      simp [this]
    · have hs := Nat.find_spec h
      have := hge (Nat.find h)
      change 1 < γ (Nat.find h)
      omega
  · left
    funext i
    simp only [ne_eq, not_exists, not_not] at h
    simp [h i]

/-- The constant-one sequence, the lex-minimal extension of `[1]`, has upper average `1`, as
the Average Condition of a nonempty prefix gives. -/
example : binomidUpperAverage (fun _ => 1) = 1 := by
  obtain ⟨i, hi, heq⟩ :=
    IsLexMinimalExtension.binomidAverageCondition ⟨1, isLexMinimalExtensionOf_one⟩
  have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have havg : binomidAverage (fun _ => 1) i = 1 := by simp [binomidAverage, hi0]
  rw [heq, havg]
  norm_cast

end MathlibExtTest.NumberTheory.BinomidIndexBinomidAverageCondition
