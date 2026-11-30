/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDOverlapDenNeTwo
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt

open scoped Pointwise

private theorem concrete_union (x : ℝ) :
    realIntervalSet 3 ∪ realAPSet x 2 2 = {0, 1, 2, x, x + 2, x + 4} := by
  classical
  ext y
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_realIntervalSet_iff, mem_realAPSet_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> interval_cases i <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨0, by decide, by norm_num⟩
    · exact Or.inl ⟨1, by decide, by norm_num⟩
    · exact Or.inl ⟨2, by decide, by norm_num⟩
    · exact Or.inr ⟨0, by decide, by norm_num⟩
    · exact Or.inr ⟨1, by decide, by norm_num⟩
    · exact Or.inr ⟨2, by decide, by norm_num⟩

private theorem counts_of_image {G : Type*} [AddGroup G] [DecidableEq G] (F : Finset G)
    (f : G →+ ℝ) (hf : Function.Injective f)
    (h : (F + F).card = 17 ∧ (F - F).card = 21) :
    ((F.image f) + F.image f).card = 17 ∧ ((F.image f) - F.image f).card = 21 := by
  classical
  have hsub : (F - F).image f = F.image f - F.image f := by
    simp only [sub_eq_add_neg, Finset.image_add f, Finset.image_neg f]
  rw [← Finset.image_add f, ← hsub, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf]
  exact h

-- Clear the denominator by counting in ℤ and mapping z to z/3.
example : let A := realIntervalSet 3 ∪ realAPSet (1 / 3) 2 2
    (A + A).card = 17 ∧ (A - A).card = 21 := by
  classical
  let F : Finset ℤ := {0, 3, 6, 1, 7, 13}
  let f : ℤ →+ ℝ :=
    { toFun := fun z => (z : ℝ) / 3
      map_zero' := by simp
      map_add' := by intro a b; simp [add_div] }
  have hf : Function.Injective f := by
    intro a b hab
    change (a : ℝ) / 3 = (b : ℝ) / 3 at hab
    exact_mod_cast (show (a : ℝ) = b by linarith)
  have hF : F.image f = realIntervalSet 3 ∪ realAPSet (1 / 3) 2 2 := by
    rw [concrete_union]
    norm_num [F, f, Finset.image_insert]
  have h : (F + F).card = 17 ∧ (F - F).card = 21 := by decide
  simpa only [hF] using counts_of_image F f hf h

-- For the irrational example, count the integer pairs (a, b) encoding a + b * √2.
example : let A := realIntervalSet 3 ∪ realAPSet (Real.sqrt 2) 2 2
    (A + A).card = 17 ∧ (A - A).card = 21 := by
  classical
  let F : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (0, 1), (2, 1), (4, 1)}
  let f : (ℤ × ℤ) →+ ℝ :=
    { toFun := fun p => (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2
      map_zero' := by simp
      map_add' := by intro p q; simp [add_mul]; ring }
  have hf : Function.Injective f := by
    intro a b hab
    change (a.1 : ℝ) + (a.2 : ℝ) * Real.sqrt 2 = (b.1 : ℝ) + (b.2 : ℝ) * Real.sqrt 2 at hab
    have hs : a.2 = b.2 := by
      by_contra hne
      apply (irrational_sqrt_two.intCast_mul (sub_ne_zero.mpr hne)).ne_int (b.1 - a.1)
      push_cast
      linarith
    rw [hs] at hab
    exact Prod.ext (by exact_mod_cast add_right_cancel hab) hs
  have hF : F.image f = realIntervalSet 3 ∪ realAPSet (Real.sqrt 2) 2 2 := by
    rw [concrete_union]
    norm_num [F, f, Finset.image_insert, add_comm]
  have h : (F + F).card = 17 ∧ (F - F).card = 21 := by decide
  simpa only [hF] using counts_of_image F f hf h

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (1 / 3) 2 2) := by
  apply not_isMSTDSet_intervalAP_overlap_of_den_ne_two 3 2 2 (1 / 3)
    (by decide) (by decide) (by decide) (by decide)
  · exact Or.inr ⟨0, 1, 3, by decide, by decide, by decide, by decide, by norm_num⟩
  · norm_num
  · norm_num

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (Real.sqrt 2) 2 2) := by
  apply not_isMSTDSet_intervalAP_overlap_of_den_ne_two 3 2 2 (Real.sqrt 2)
    (by decide) (by decide) (by decide) (by decide) (Or.inl irrational_sqrt_two)
  · exact Real.sqrt_pos.2 (by norm_num)
  · norm_num

end MetaMathlibExt
