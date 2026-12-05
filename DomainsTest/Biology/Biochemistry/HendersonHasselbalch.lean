/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.HendersonHasselbalch
import Mathlib.Tactic.NormNum

/-!
# Tests for the Henderson–Hasselbalch equation
-/

open Domains.Biology.Biochemistry.HendersonHasselbalch

/-- `log₁₀ (1 / 100) = -2`: the hydrogen-ion concentration `1 / 100` has pH 2. -/
private lemma logb_hundredth : Real.logb 10 (1 / 100) = -2 := by
  rw [show (1 / 100 : ℝ) = 10 ^ (-2 : ℝ) by norm_num [Real.rpow_neg],
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- `log₁₀ (1 / 10) = -1`: the concentration `1 / 10` has pH (or pKa) 1. -/
private lemma logb_tenth : Real.logb 10 (1 / 10) = -1 := by
  rw [show (1 / 10 : ℝ) = 10 ^ (-1 : ℝ) by norm_num [Real.rpow_neg],
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- Non-vacuity: `h = 1 / 100` (pH 2), `Ka = 1 / 10` (pKa 1), `[HA] = 1` and `[A⁻] = 10` satisfy
`h [A⁻] = Ka [HA]` with `C = 11`, and the theorem gives `pH = pKa + log₁₀ 10` and the
deprotonated fraction `10 / 11 = 1 / (1 + 10 ^ (1 - 2))`. -/
example : (2 : ℝ) = 1 + Real.logb 10 (10 / 1) ∧
    (10 : ℝ) / 11 = 1 / (1 + (10 : ℝ) ^ ((1 : ℝ) - 2)) := by
  have h := henderson_hasselbalch (Ka := 1 / 10) (h := 1 / 100) (HA := 1) (A := 10) (C := 11)
    (pH := 2) (pKa := 1) (by norm_num) (by norm_num) (by rw [logb_hundredth]; norm_num)
    (by rw [logb_tenth]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1 (by norm_num) (by norm_num), h.2.1⟩

/-- At `h = Ka = 1 / 10` with `[HA] = [A⁻] = 1` and `C = 2`, pH equals pKa and half of the
group is deprotonated: `1 / 2 = 1 / (1 + 10 ^ (1 - 1))`, and the midpoint criterion holds. -/
example : (1 : ℝ) / 2 = 1 / (1 + (10 : ℝ) ^ ((1 : ℝ) - 1)) ∧
    ((1 : ℝ) / 2 = 1 / 2 ↔ (1 : ℝ) = 1) := by
  have h := henderson_hasselbalch (Ka := 1 / 10) (h := 1 / 10) (HA := 1) (A := 1) (C := 2)
    (pH := 1) (pKa := 1) (by norm_num) (by norm_num) (by rw [logb_tenth]; norm_num)
    (by rw [logb_tenth]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.2.1, h.2.2.2.2.2.2.1⟩

/-- Away from `pKa` the deprotonated fraction is not `1 / 2`: at pH 2 and pKa 1 it is
`10 / 11`, and the midpoint criterion rejects `1 / 2`. -/
example : (10 : ℝ) / 11 ≠ 1 / 2 := by
  have h := henderson_hasselbalch (Ka := 1 / 10) (h := 1 / 100) (HA := 1) (A := 10) (C := 11)
    (pH := 2) (pKa := 1) (by norm_num) (by norm_num) (by rw [logb_hundredth]; norm_num)
    (by rw [logb_tenth]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro hhalf
  exact absurd (h.2.2.2.2.2.2.1.1 hhalf) (by norm_num)

/-- Client: for alanine's second step, `pKa = 9.69`, at pH 9.00 the ratio `[A⁻] / [HA]` is
`10 ^ (-0.69)`, that is `log₁₀ ([A⁻] / [HA]) = -0.69` (McMurry, Section 26.2). -/
example {Ka h HA A C : ℝ} (hKa : 0 < Ka) (hh : 0 < h) (hpH : (9 : ℝ) = -Real.logb 10 h)
    (hpKa : (9.69 : ℝ) = -Real.logb 10 Ka) (heq : h * A = Ka * HA) (hC : HA + A = C)
    (hC₀ : 0 < C) (hHA : 0 < HA) (hA : 0 < A) : Real.logb 10 (A / HA) = -0.69 := by
  have := (henderson_hasselbalch hKa hh hpH hpKa heq hC hC₀).1 hHA hA
  linarith
