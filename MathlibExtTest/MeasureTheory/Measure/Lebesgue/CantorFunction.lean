/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.Lebesgue.CantorFunction

@[expose] public section

open MeasureTheory Set

namespace MathlibExtTest.MeasureTheory.Measure.Lebesgue.CantorFunction

/-- The Cantor function takes the value one at the right endpoint of the unit interval. -/
example : cantorFunction 1 = 1 := by simp [cantorFunction]

/-- The convention outside `[0, 1]`: the Cantor function is `0` on negative reals. -/
example : cantorFunction (-1) = 0 := by norm_num [cantorFunction]

/-- The base-3 representation `1/3 = 0.1000…₃`, which contains a digit `1`, gives the value
`1/2`, the same value as the representation `0.0222…₃` with digits `0` and `2`. -/
example : cantorFunction (1 / 3) = 1 / 2 := by
  let a : ℕ → Fin 3 := fun i ↦ if i = 0 then 1 else 0
  have ha : Real.ofDigits a = 1 / 3 := by
    rw [Real.ofDigits_eq_sum_add_ofDigits a 1]
    have : (fun i ↦ a (i + 1)) = fun _ ↦ 0 := by
      funext i
      simp [a]
    rw [this]
    simp [Real.ofDigits, Real.ofDigitsTerm, a]
  rw [← ha, cantorFunction_ofDigits_of_eq_one (n := 0) (by simp [a]) (by simp)]
  norm_num

/-- The Cantor set is an uncountable Lebesgue null set. -/
example : ¬ cantorSet.Countable ∧ volume cantorSet = 0 :=
  ⟨not_countable_cantorSet, volume_cantorSet⟩

/-- Every point of `[0, 1]` is the value of the Cantor function at some point of the Cantor
set. -/
example (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : ∃ x ∈ cantorSet, cantorFunction x = y := by
  rw [← image_cantorFunction_cantorSet] at hy
  exact hy

/-- The Cantor set contains no nondegenerate closed interval. -/
example {a b : ℝ} (hab : a < b) : ¬ Icc a b ⊆ cantorSet := fun h ↦
  hab.ne (subsingleton_of_ordConnected_of_subset_cantorSet ordConnected_Icc h
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le))

end MathlibExtTest.MeasureTheory.Measure.Lebesgue.CantorFunction
