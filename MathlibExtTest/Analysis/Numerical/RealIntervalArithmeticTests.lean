/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.RealIntervalArithmetic
import Mathlib.Tactic.NormNum

/-! # Regression tests for exact real interval arithmetic -/

open Set NonemptyInterval
open scoped Pointwise

private abbrev X : NonemptyInterval ℝ := ⟨(1, 4), by norm_num⟩
private abbrev Y : NonemptyInterval ℝ := ⟨(-2, 3), by norm_num⟩
private abbrev U : NonemptyInterval ℝ := ⟨(-4, 5), by norm_num⟩

-- Lower and upper sums come from matching ends; differences come from opposite ends.
example : ((X.realArithmetic Y).sum : Set ℝ) = Icc (-1) 7 := by
  rw [NonemptyInterval.coe_def, (X.realArithmetic Y).sum_endpoints]
  norm_num [X, Y]

example : ((X.realArithmetic Y).difference : Set ℝ) = Icc (-2) 6 := by
  rw [NonemptyInterval.coe_def, (X.realArithmetic Y).difference_endpoints]
  norm_num [X, Y]

-- These are independent pairs of members, not paired by the order of the endpoints.
example : (0 : ℝ) ∈ ((X.realArithmetic Y).sum : Set ℝ) ∧
    (6 : ℝ) ∈ ((X.realArithmetic Y).difference : Set ℝ) := by
  rw [(X.realArithmetic Y).sum_set, (X.realArithmetic Y).difference_set]
  exact ⟨mem_add.2 ⟨1, by norm_num [X, NonemptyInterval.coe_def], -1,
    by norm_num [Y, NonemptyInterval.coe_def], by norm_num⟩,
    mem_sub.2 ⟨4, by norm_num [X, NonemptyInterval.coe_def], -2,
      by norm_num [Y, NonemptyInterval.coe_def], by norm_num⟩⟩

-- The corners are 8, -10, -12, and 15. Coordinatewise multiplication misses the minimum.
example : ((Y.realArithmetic U).product : Set ℝ) = Icc (-12) 15 := by
  rw [NonemptyInterval.coe_def, (Y.realArithmetic U).product_endpoints]
  norm_num [Y, U, min_def, max_def]

-- Independently check that a degenerate product consists of its single point.
example : (((pure (-2)).realArithmetic (pure 3)).product : Set ℝ) = {-6} := by
  rw [((pure (-2)).realArithmetic (pure 3)).product_set, coe_pure, coe_pure,
    singleton_mul_singleton]
  norm_num

-- [1,2] / [-4,-2] = [1,2] * [-1/2,-1/4] = [-1,-1/4].
noncomputable section

private abbrev A : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
private abbrev B : NonemptyInterval ℝ := ⟨(-4, -2), by norm_num⟩
private abbrev B' : NonemptyInterval ℝ := ⟨((-1 : ℝ) / 2, (-1 : ℝ) / 4), by norm_num⟩

example (h : 0 ∉ (B : Set ℝ)) : ((A.realArithmetic B).quotient h : Set ℝ) = Icc (-1) (-1 / 4) := by
  have hrecip : Icc B.snd⁻¹ B.fst⁻¹ = (B' : Set ℝ) := by
    rw [NonemptyInterval.coe_def]
    norm_num [B, B']
  rw [(A.realArithmetic B).quotient_reciprocal h, hrecip, ← (A.realArithmetic B').product_set,
    NonemptyInterval.coe_def, (A.realArithmetic B').product_endpoints]
  norm_num [A, B', min_def, max_def]

-- A quotient by a positive point interval is exactly one point in this case.
example (h : 0 ∉ (pure (2 : ℝ) : Set ℝ)) :
    (((pure 6).realArithmetic (pure 2)).quotient h : Set ℝ) = {3} := by
  rw [((pure 6).realArithmetic (pure 2)).quotient_set h, coe_pure, coe_pure,
    singleton_div_singleton]
  norm_num

-- Neither endpoint nor interior occurrences of zero permit a quotient.
example : ¬ (0 ∉ ((⟨(0, 2), by norm_num⟩ : NonemptyInterval ℝ) : Set ℝ)) := by
  norm_num [NonemptyInterval.coe_def]

example : ¬ (0 ∉ ((⟨(-2, 0), by norm_num⟩ : NonemptyInterval ℝ) : Set ℝ)) := by
  norm_num [NonemptyInterval.coe_def]

example : ¬ (0 ∉ ((⟨(-1, 1), by norm_num⟩ : NonemptyInterval ℝ) : Set ℝ)) := by
  norm_num [NonemptyInterval.coe_def]

-- A client uses only the membership and quotient specifications, including for interior inputs.
example : (-(2 : ℝ) / 3) ∈ ((A.realArithmetic B).quotient (by
    norm_num [B, NonemptyInterval.coe_def]) : Set ℝ) := by
  rw [(A.realArithmetic B).quotient_set]
  exact mem_div.2 ⟨2, by norm_num [A, NonemptyInterval.coe_def], -3,
    by norm_num [B, NonemptyInterval.coe_def], by norm_num⟩
