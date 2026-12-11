/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.BileSaltFraction
import Mathlib.Tactic.NormNum

/-!
# Tests for the bile-salt fraction bounds
-/

open Domains.Biology.Biochemistry.BileSaltFraction

-- At zero radius the interval collapses, even though the total concentration is not fixed.
example {A : ℝ} (hA : 0 < A) : A / (A + A) = 1 / 2 := by
  have h := bileSaltFraction_bounds (Ka := 1) (h := 1) (HA := A) (A := A) (C := A + A)
    (pH := 0) (pKa := 0) (by norm_num) (by norm_num) (by simp) (by simp) rfl rfl (by positivity)
  have hs := (h.2.1 0 (by norm_num)).1
  norm_num at hs
  exact hs

-- At pH 0 and pKa 1 the salt attains the lower endpoint; both forms still have at least 1/11.
example {HA A C : ℝ} (heq : A = 1 / 10 * HA) (hC : HA + A = C) (hC₀ : 0 < C) :
    A / C = 1 / 11 ∧ 1 / 11 ≤ HA / C := by
  have hpKa : (1 : ℝ) = -Real.logb 10 (1 / 10) := by
    simp [one_div, Real.logb_inv]
  have h := bileSaltFraction_bounds (Ka := 1 / 10) (h := 1) (pH := 0) (pKa := 1)
    (by norm_num) (by norm_num) (by simp) hpKa (by simpa using heq) hC hC₀
  have hlow := ((h.2.1 1 (by norm_num)).2.1).2 (by norm_num)
  exact ⟨by norm_num at hlow ⊢; exact hlow, ((h.2.2 (by norm_num)).2).1⟩

-- At a half-unit above pKa the upper endpoint is attained, for a nonintegral radius.
example {Ka h HA A C pKa : ℝ} (hKa : 0 < Ka) (hh : 0 < h)
    (hpH : pKa + 1 / 2 = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka)
    (heq : h * A = Ka * HA) (hC : HA + A = C) (hC₀ : 0 < C) :
    A / C = 10 ^ (1 / 2 : ℝ) / (1 + 10 ^ (1 / 2 : ℝ)) := by
  have h := bileSaltFraction_bounds hKa hh hpH hpKa heq hC hC₀
  have hw := h.2.1 (1 / 2) (by norm_num)
  exact hw.2.2.2 (by norm_num)

-- A caller can supply an arbitrary real radius directly. No negative radius is admissible.
example {Ka h HA A C pH pKa k : ℝ} (hKa : 0 < Ka) (hh : 0 < h)
    (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka) (heq : h * A = Ka * HA)
    (hC : HA + A = C) (hC₀ : 0 < C) (hw : |pH - pKa| ≤ k) :
    ¬ k < 0 ∧ A / C ≤ 10 ^ k / (1 + 10 ^ k) := by
  have bounds := (bileSaltFraction_bounds hKa hh hpH hpKa heq hC hC₀).2.1 k hw
  exact ⟨not_lt.mpr ((abs_nonneg _).trans hw), bounds.1.2⟩

-- Two units above pKa, the salt can exceed the one-unit ceiling. The data are realized,
-- for instance, by HA = 1, A = 100, C = 101.
example {HA A C : ℝ} (heq : (1 / 100) * A = HA) (hC : HA + A = C) (hC₀ : 0 < C) :
    10 / 11 < A / C := by
  have hpH : (2 : ℝ) = -Real.logb 10 (1 / 100) := by
    rw [show (1 / 100 : ℝ) = 10 ^ (-2 : ℝ) by norm_num [Real.rpow_neg],
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have h := bileSaltFraction_bounds (Ka := 1) (h := 1 / 100) (pH := 2) (pKa := 0)
    (by norm_num) (by norm_num) hpH (by simp) (by simpa using heq) hC hC₀
  have htop := (h.2.1 2 (by norm_num)).2.2.2 (by norm_num)
  rw [htop]
  norm_num

-- A positive-radius interior point is neither endpoint: both equality converses are needed.
example {A : ℝ} (hA : 0 < A) : 1 / 11 < A / (A + A) ∧ A / (A + A) < 10 / 11 := by
  have h := bileSaltFraction_bounds (Ka := 1) (h := 1) (HA := A) (A := A) (C := A + A)
    (pH := 0) (pKa := 0) (by norm_num) (by norm_num) (by simp) (by simp) rfl rfl (by positivity)
  obtain ⟨hmem, hlo, hhi⟩ := h.2.1 1 (by norm_num)
  norm_num at hlo hhi hmem
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hlo), lt_of_le_of_ne hmem.2 hhi⟩
