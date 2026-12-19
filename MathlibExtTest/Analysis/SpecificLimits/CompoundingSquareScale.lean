/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecificLimits.CompoundingSquareScale
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Filter Real
open scoped Topology

-- Recover the fixed-numerator compound interest limit, including negative x, from the criterion.
example (x : ℝ) : Tendsto (fun n : ℕ => (1 + x / n) ^ n) atTop (𝓝 (exp x)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs : Tendsto (fun n : ℕ => n * (x / n) ^ 2) atTop (𝓝 0) := by
    apply (hn.const_div_atTop (x ^ 2)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
  have hr := (Real.tendsto_compounding_ratio_iff (hn.const_div_atTop x) 0).mpr hs
  have hlim := hr.mul_const (exp x)
  apply (show Tendsto _ atTop (𝓝 (exp x)) from by simpa using hlim).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have he : (n : ℝ) * (x / n) = x := by field_simp
  simp [he]

-- At the square-root scale the correction is nontrivial for either sign of t.
example (t : ℝ) : let u := fun n : ℕ => t / √(n : ℝ)
    Tendsto (fun n : ℕ => (1 + u n) ^ n / exp (n * u n)) atTop (𝓝 (exp (-(t ^ 2) / 2))) := by
  intro u
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (Real.tendsto_compounding_ratio_iff (u := u) (hroot.const_div_atTop t) _).mpr
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  dsimp [u]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp

-- A fourth-root denominator is too small: the normalized ratio tends to zero, not one.
example : let u := fun n : ℕ => 1 / √(√(n : ℝ))
    Tendsto (fun n : ℕ => (1 + u n) ^ n / exp (n * u n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ => (1 + u n) ^ n / exp (n * u n)) atTop (𝓝 1) := by
  intro u
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto u atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp hroot).const_div_atTop 1
  have hs : Tendsto (fun n : ℕ => n * u n ^ 2) atTop atTop := by
    apply hroot.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
    have hn : 0 < (n : ℝ) := by exact_mod_cast h
    change √(n : ℝ) = n * (1 / √(√(n : ℝ))) ^ 2
    rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _), mul_one_div]
    exact (eq_div_iff (Real.sqrt_pos_of_pos hn).ne').mpr (by rw [← sq, Real.sq_sqrt hn.le])
  have hr := (Real.tendsto_compounding_ratio_zero_iff hu).mpr hs
  exact ⟨hr, fun h => zero_ne_one (tendsto_nhds_unique hr h)⟩

-- Conversely, a positive observed ratio recovers the square scale, without a sign assumption.
example {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : Tendsto (fun n : ℕ => (1 + u n) ^ n / exp (n * u n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => n * u n ^ 2) atTop (𝓝 0) :=
  (Real.tendsto_compounding_ratio_iff hu 0).mp (by simpa using h)

-- Infinitely many zero increments rule out a vanishing ratio: the square scale is then
-- zero infinitely often, whereas the converse would make it eventually greater than one.
example {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hz : ∃ᶠ n in atTop, u n = 0) :
    ¬ Tendsto (fun n : ℕ => (1 + u n) ^ n / exp (n * u n)) atTop (𝓝 0) := by
  intro hr
  have hs := (Real.tendsto_compounding_ratio_zero_iff hu).mp hr
  have he : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < n * u n ^ 2 := hs.eventually (eventually_gt_atTop 1)
  obtain ⟨n, hn, hlarge⟩ := (hz.and_eventually he).exists
  norm_num [hn] at hlarge
