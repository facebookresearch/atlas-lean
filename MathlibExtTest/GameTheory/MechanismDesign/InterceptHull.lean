/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.InterceptHull
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the intercept-raising hull

`r = min (2q) (1 - q)`, `r(0) = 0`, peak `2/3` at `1/3`.
* Raising the intercept to `c = 1/2`: the hull is `min (1/2 + q/2) (1 - q)`; checked at `q = 1/6`
  (value `7/12 > r(1/6) = 1/3`, the raise) and at `q = 1/2` (value `1/2 = r(1/2)`, unchanged), and
  `interceptHull_zero` gives `1/2` at `0`.
* Control for `c > r(0)` in `interceptHull_zero`: at `c = -1` the hull is `0` at `0`, not `-1`.
* Lipschitz bound in the level between `c = 1/2` and `c = 1` at `q = 1/6`.
-/

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.InterceptHull

/-- The curve `min (2q) (1 - q)`. -/
private noncomputable def r (q : ℝ) : ℝ := min (2 * q) (1 - q)

private lemma r_cont : ContinuousOn r (Icc 0 1) := by unfold r; fun_prop

private lemma maj_half : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ interceptMajorants r (1 / 2) := by
  refine ⟨le_rfl, fun x hx => ?_⟩
  simp only [r]
  rcases le_total x (1 / 3) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private lemma maj_tail (c : ℝ) (hc : c ≤ 1) : ((-1 : ℝ), (1 : ℝ)) ∈ interceptMajorants r c :=
  ⟨hc, fun x _ => (min_le_right _ _).trans (by linarith)⟩

/-- The raise at `q = 1/6`: `7/12`. -/
example : interceptHull r (1 / 2) (1 / 6) = 7 / 12 := by
  apply le_antisymm
  · have := interceptHull_le_line (⟨by norm_num, by norm_num⟩ : (1 / 6 : ℝ) ∈ Icc 0 1) maj_half
    norm_num at this ⊢; linarith
  · have h0 := le_interceptHull_zero (c := 1 / 2) r_cont
    have h3 := le_interceptHull (c := 1 / 2) r_cont
      (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Icc 0 1)
    have hcv := (concaveOn_interceptHull (c := 1 / 2) r_cont).2
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcv
    norm_num [r] at h3 hcv ⊢
    linarith

/-- Above the peak the hull keeps `r`: `1/2` at `q = 1/2`. -/
example : interceptHull r (1 / 2) (1 / 2) = 1 / 2 := by
  apply le_antisymm
  · have := interceptHull_le_line (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
      (maj_tail (1 / 2) (by norm_num))
    norm_num at this ⊢; linarith
  · have := le_interceptHull (c := 1 / 2) r_cont
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    norm_num [r] at this ⊢; linarith

/-- `interceptHull_zero` with `c = 1/2 > r(0) = 0`. -/
example : interceptHull r (1 / 2) 0 = 1 / 2 := interceptHull_zero r_cont (by norm_num [r])

/-- Control: for `c = -1 ≤ r(0)` the hull is `0` at `0`, not `-1`. -/
example : interceptHull r (-1) 0 = 0 := by
  apply le_antisymm
  · have hmaj : ((2 : ℝ), (0 : ℝ)) ∈ interceptMajorants r (-1) :=
      ⟨by norm_num, fun x _ => by simp only [r]; linarith [min_le_left (2 * x) (1 - x)]⟩
    have := interceptHull_le_line (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hmaj
    simpa using this
  · have := le_interceptHull (c := -1) r_cont (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    norm_num [r] at this ⊢; linarith

/-- Lipschitz in the level: between `c = 1/2` and `c = 1` the values at `1/6` differ by at most
`1/2`. -/
example : |interceptHull r (1 / 2) (1 / 6) - interceptHull r 1 (1 / 6)| ≤ 1 / 2 := by
  have := abs_interceptHull_sub_le (c := 1 / 2) (c' := 1) r_cont
    (⟨by norm_num, by norm_num⟩ : (1 / 6 : ℝ) ∈ Icc 0 1)
  norm_num at this ⊢; linarith

#print axioms concaveOn_interceptHull
#print axioms interceptHull_zero
#print axioms abs_interceptHull_sub_le

-- The zero line majorizes the zero curve, but misses the required intercept one.
example : (∀ q ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ 0 * q + 0) ∧
    ¬ interceptHull (fun _ : ℝ => (0 : ℝ)) 1 0 ≤ 0 := by
  constructor
  · intros; simp
  · rw [interceptHull_zero continuousOn_const (by norm_num)]
    norm_num

end MathlibExtTest.GameTheory.MechanismDesign.InterceptHull
