/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.CentralBinomProductInequality

/-!
# Tests for Allen's inequality for central binomial products
-/

open MetaMathlibExt

-- The endpoint `a = 0` gives a strict bound for every positive shift.
example (x b : ℕ) (hx : 0 < x) (hb : 0 < b) :
    b.centralBinom < (x + 2 * b).choose b := by
  obtain ⟨hle, heq⟩ := centralBinom_add_le_centralBinom_mul_choose_of_le x 0 b hx hb (by omega)
  simpa using hle.lt_of_ne (fun h => Nat.zero_ne_one (heq.mp h).2)

example (b : ℕ) (hb : 0 < b) : (1 + b).centralBinom = 2 * (1 + 2 * b).choose b :=
  (centralBinom_add_le_centralBinom_mul_choose_of_le 1 1 b (by decide) hb le_rfl).2.mpr ⟨rfl, rfl⟩

-- The next diagonal value already gives strict inequality.
example (b : ℕ) (hb : 0 < b) : (2 + b).centralBinom < 6 * (2 + 2 * b).choose b := by
  obtain ⟨hle, heq⟩ := centralBinom_add_le_centralBinom_mul_choose_of_le 2 2 b (by decide) hb le_rfl
  exact hle.lt_of_ne (fun h => (by decide : (2 : ℕ) ≠ 1) (heq.mp h).1)

-- For m = 2, n = r = 1, the two factors reduce to the bounds below. Check them
-- independently from C(2,1) = 2, rational bounds on π, and a lower bound on exp(1/8).
example : Real.exp (-(1 / 8 : ℝ)) * (4 / Real.sqrt Real.pi) < ((2 : ℕ).choose 1 : ℝ) ∧
    ((2 : ℕ).choose 1 : ℝ) < 4 / Real.sqrt Real.pi := by
  have hchoose : (2 : ℕ).choose 1 = 2 := by decide
  rw [hchoose, Nat.cast_ofNat]
  have hs : 0 < Real.sqrt Real.pi := by positivity
  have hlow : (256 / 145 : ℝ) < Real.sqrt Real.pi := by
    apply (Real.lt_sqrt (by norm_num)).2
    linarith [Real.pi_gt_d2]
  have hhigh : Real.sqrt Real.pi < 2 := (Real.sqrt_lt (by positivity) (by norm_num)).2 (by
    linarith [Real.pi_lt_four])
  have he : (145 / 128 : ℝ) ≤ Real.exp (1 / 8) := by
    convert Real.quadratic_le_exp_of_nonneg (x := (1 / 8 : ℝ)) (by norm_num) using 1
    norm_num
  have hen : Real.exp (-(1 / 8 : ℝ)) ≤ 128 / 145 := by
    rw [Real.exp_neg, ← one_div]
    convert one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 145 / 128) he using 1
    norm_num
  constructor
  · rw [← mul_div_assoc, div_lt_iff₀ hs]
    linarith only [hlow, hen]
  · rw [lt_div_iff₀ hs]
    linarith only [hhigh]

-- Client of the public theorem at the same parameters, exposing the upper bound.
example : ((2 : ℕ).choose 1 : ℝ) < (4 * Real.sqrt 2) / Real.sqrt (2 * Real.pi) := by
  have h := (choose_mul_mul_bounds 2 1 1 (by decide) (by decide) (by decide)).2
  norm_num at h ⊢
  convert h using 1
  ring
