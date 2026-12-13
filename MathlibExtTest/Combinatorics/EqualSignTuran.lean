/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EqualSignTuran
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Two full segments versus their four corners -/

open MetaMathlibExt Set Filter Asymptotics

private abbrev unitSign : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {1, 2}

-- A copy of just the endpoints is not a copy of the pattern: already 0, 1/2 and 1 on the
-- lower segment would need three distinct horizontal coordinates among the two available.
example : ¬ PointSetContainsPattern (({0, 1} : Set ℝ) ×ˢ ({1, 2} : Set ℝ)) unitSign := by
  rintro ⟨f, g, hgap, _, hmem⟩
  have h (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : (x, (1 : ℝ)) ∈ unitSign :=
    ⟨⟨h₀, h₁⟩, Or.inl rfl⟩
  have ha := h 0 le_rfl zero_le_one
  have hb := h (1 / 2) (by norm_num) (by norm_num)
  have hc := h 1 zero_le_one le_rfl
  have ab : 1 / 2 - 0 ≤ f (1 / 2) - f 0 := hgap _ hb _ ha (by norm_num)
  have bc : 1 - 1 / 2 ≤ f 1 - f (1 / 2) := hgap _ hc _ hb (by norm_num)
  have corners {x : ℝ} (hx : (x, (1 : ℝ)) ∈ unitSign) : f x = 0 ∨ f x = 1 := (hmem _ hx).1
  rcases corners ha with h₀ | h₀ <;> rcases corners hb with h₁ | h₁ <;>
    rcases corners hc with h₂ | h₂ <;> linarith

-- The area scale for two unit segments grows strictly faster than the side length,
-- but occupies a vanishing proportion of a square's area.
example : (fun n : ℝ => n) =o[atTop] (fun n : ℝ => opx n unitSign) ∧
    (fun n : ℝ => opx n unitSign) =o[atTop] (fun n : ℝ => n ^ 2) := by
  have scale : (fun n : ℝ => opx n unitSign) =Θ[atTop] (fun n : ℝ => n ^ (3 / 2 : ℝ)) := by
    simpa only [unitSign, mul_one, Real.one_rpow, one_mul] using
      opx_equal_sign_isTheta one_pos one_pos
  have compare (a b : ℝ) (hab : a < b) :
      (fun n : ℝ => n ^ a) =o[atTop] (fun n : ℝ => n ^ b) := by
    refine isLittleO_iff_tendsto' ?_ |>.2 ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn hz
      exact absurd hz (Real.rpow_pos_of_pos hn _).ne'
    · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
      rw [← Real.rpow_sub hn, neg_sub]
  constructor
  · simpa only [Real.rpow_one] using
      (compare 1 (3 / 2) (by norm_num)).trans_isBigO scale.symm.isBigO
  · simpa only [Real.rpow_ofNat] using
      scale.isBigO.trans_isLittleO (compare (3 / 2) 2 (by norm_num))
