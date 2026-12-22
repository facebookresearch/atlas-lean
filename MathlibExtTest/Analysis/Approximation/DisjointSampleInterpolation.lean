/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.DisjointSampleInterpolation
import Mathlib.Order.Interval.Set.Infinite

open DisjointSampleInterpolation Set Metric

private abbrev J := Icc (0 : ℝ) 1

-- Lebl II, Exercise 8.1.5: the unit interval, with the usual pointwise vector space operations.
example : (∀ (f g : C(J, ℝ)) x, (f + g) x = f x + g x) ∧
    (∀ (c : ℝ) (f : C(J, ℝ)) x, (c • f) x = c * f x) ∧ ¬ FiniteDimensional ℝ C(J, ℝ) := by
  let _ : Infinite J := Set.Icc.infinite zero_lt_one
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, not_finiteDimensional J⟩

private def site (b : Bool) : J := ⟨if b then 1 else 0, by cases b <;> norm_num⟩

private theorem separated (i j : Bool) (h : i ≠ j) : 1 ≤ dist (site i) (site j) := by
  cases i <;> cases j <;> norm_num [site, Subtype.dist_eq, Real.dist_eq] at *

private noncomputable def mid : J := ⟨1 / 2, by norm_num⟩

private theorem mid_far (i : Bool) : 1 / 2 ≤ dist mid (site i) := by
  cases i <;> norm_num [mid, site, Subtype.dist_eq, Real.dist_eq]

-- Endpoint data are recovered with unchanged norm; both open support balls omit their midpoint.
example (a : Bool → ℝ) : ∃ f : C(J, ℝ), f (site false) = a false ∧ f (site true) = a true ∧
    ‖f‖ = ‖a‖ ∧ f mid = 0 := by
  obtain ⟨E, he, -, hoff⟩ := isometric_interpolation site zero_lt_one separated
  exact ⟨E a, he a false, he a true, E.norm_map a, hoff a mid mid_far⟩

-- The least common Lipschitz factor for the two endpoints is exactly two.
example : IsLeast {K : ℝ | ∃ E : (Bool → ℝ) → J → ℝ, (∀ a i, E a (site i) = a i) ∧
    ∀ a x y, |E a x - E a y| ≤ K * ‖a‖ * dist x y} 2 := by
  have hpair : ∃ i j, i ≠ j ∧ dist (site i) (site j) = 1 :=
    ⟨false, true, by decide, by norm_num [site, Subtype.dist_eq, Real.dist_eq]⟩
  simpa using least_lipschitz_factor site zero_lt_one separated hpair

-- Even a nonlinear algorithm reading both endpoints cannot approximate every function in the
-- unit ball to error at most one half.
example (A : (Bool → ℝ) → C(J, ℝ)) : ∃ f : C(J, ℝ), ‖f‖ ≤ 1 ∧
    1 / 2 < ‖A (fun i => f (site i)) - f‖ := by
  have hm : mid ∉ range site := by
    rintro ⟨i, h⟩; have hf := mid_far i; rw [h, dist_self] at hf; norm_num at hf
  by_contra! h
  have hle : (1 : ℝ) ≤ 1 / 2 := (least_recovery_error site hm).2 ⟨A, h⟩
  norm_num at hle
