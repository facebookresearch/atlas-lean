/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.IntervalCases
import MathlibExt.Analysis.FlatLittlewood.Defs
import MathlibExt.Combinatorics.Discrepancy.LinearDiscrepancy
import MathlibExt.Analysis.FlatLittlewood.RudinShapiro
import MathlibExt.Analysis.FlatLittlewoodPoly

open MathlibExt.Analysis.FlatLittlewood
open MathlibExt.Analysis.FlatLittlewoodPolyWanted.FlatLittlewoodPoly
open Polynomial

-- `P_2 = 1 + z + z^2 - z^3` and `Q_2 = 1 + z - z^2 + z^3`.
example : (List.range 4).map (rsP 2) = [1, 1, 1, -1] := by decide

example : (List.range 4).map (rsQ 2) = [1, 1, -1, 1] := by decide

-- Coefficients past the degree vanish.
example : rsP 2 4 = 0 ∧ rsQ 2 5 = 0 := by decide

-- The first eight terms of the infinite Rudin–Shapiro sequence.
example : (List.range 8).map rsSeq = [1, 1, 1, -1, 1, 1, -1, 1] := by decide

-- The frequency sets for `n = 3`.
example : oddRange 3 = {1, 3, 5} := by decide

example : evenRange 3 = {2, 4, 6} := by decide

-- The integer weights: `q_ρ(0) = 1 - ρ + ρ/3` and `q_1(2) = 1/12`.
example (ρ : ℝ) : intWeight ρ 0 = 1 - ρ + ρ / 3 := by simp [intWeight]

example : intWeight 1 2 = 1 / 12 := by norm_num [intWeight]

-- `X - 1` is a Littlewood polynomial; `X` is not, since its constant coefficient is `0`.
example : IsLittlewoodPolynomial (X - C 1 : ℤ[X]) := by
  intro i hi
  rw [natDegree_X_sub_C] at hi
  interval_cases i
  · right
    rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
  · left
    rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero Nat.one_ne_zero, sub_zero]

example : ¬ IsLittlewoodPolynomial (X : ℤ[X]) := by
  intro h
  have h0 := h 0 (Nat.zero_le _)
  simp at h0
