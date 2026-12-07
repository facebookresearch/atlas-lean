/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.Forrelation
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Complexity

open MathlibExt.Complexity

-- The unique zero-bit input has Walsh sign +1, and the denominator is 1.
private theorem forrelation_zero_bits (a b : Bool) :
    forrelation (n := 0) (fun _ ↦ a) (fun _ ↦ b) =
      BooleanCube.cubeVal a * BooleanCube.cubeVal b := by
  rw [forrelation_eq_walsh_sum]
  simp

example : |forrelation (n := 0) (fun _ ↦ false) (fun _ ↦ true)| = 1 := by
  rw [forrelation_zero_bits]
  norm_num

example : ForrelationPromise (n := 0) (fun _ ↦ false) (fun _ ↦ false) true := by
  rw [forrelationPromise_iff, forrelation_zero_bits]
  norm_num

-- A large negative value is neither a yes instance nor a no instance.
example (answer : Bool) : ¬ ForrelationPromise (n := 0) (fun _ ↦ true) (fun _ ↦ false) answer := by
  rw [forrelationPromise_iff, forrelation_zero_bits]
  norm_num

-- With constant +1 outputs the 1-bit Walsh numerator is 1 + 1 + 1 - 1 = 2.
example : forrelation (n := 1) (fun _ ↦ true) (fun _ ↦ true) = 1 / Real.sqrt 2 := by
  rw [forrelation_eq_walsh_sum]
  have h : (Finset.univ : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  rw [h]
  norm_num [Finset.sum_insert]
  rw [← div_div]
  norm_num

-- The first oracle is negative only at {0,1}, the second only at {0}.
-- The four contributions after summing over x are 2, -2, 2, -2, in that order.
private theorem forrelation_cancel :
    forrelation (n := 2) (fun x ↦ decide (x ≠ {0, 1}))
      (fun y ↦ decide (y ≠ {0})) = 0 := by
  rw [forrelation_eq_walsh_sum]
  have h : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  rw [h]
  simp (config := { decide := true }) [Finset.sum_insert, Finset.insert_inter]
  norm_num

example : ForrelationPromise (n := 2) (fun x ↦ decide (x ≠ {0, 1}))
    (fun y ↦ decide (y ≠ {0})) false := by
  rw [forrelationPromise_iff, forrelation_cancel]
  norm_num

example (n : ℕ) (f g : Finset (Fin n) → Bool) :
    forrelation f g ∈ Set.Icc (-1 : ℝ) 1 := by
  exact abs_le.mp (abs_forrelation_le_one f g)

end MathlibExtTest.Complexity
