/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.IntegratedSeriesRadius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum

open Filter FormalMultilinearSeries
open scoped ENNReal NNReal Topology

-- A nonreal geometric coefficient sequence, integrated with an arbitrary complex constant.
example (C : ℂ) :
    (ofScalars ℂ (fun n => match n with
      | 0 => C
      | k + 1 => Complex.I / ((k + 1 : ℕ) : ℂ))).radius = 1 := by
  let b : ℕ → ℂ := fun n => match n with
    | 0 => C
    | k + 1 => Complex.I / ((k + 1 : ℕ) : ℂ)
  change (ofScalars ℂ b).radius = 1
  rw [ofScalars_radius_formal_primitive (c := fun _ => Complex.I) (b := b) (fun _ => rfl)]
  simpa using ofScalars_radius_eq_of_tendsto ℂ (fun _ => Complex.I) (r := 1) one_ne_zero
    (by simpa only [Complex.norm_I, div_one, NNReal.coe_one] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))))

-- At x=1 the original shifted harmonic series diverges, but its formal primitive converges.
-- An equality of radii must not be strengthened to equality of convergence sets.
example : let c := fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)
    let b := fun n : ℕ => 1 / (n : ℝ) ^ 2
    (ofScalars ℝ b).radius = (ofScalars ℝ c).radius ∧ ¬ Summable c ∧ Summable b := by
  dsimp only
  refine ⟨ofScalars_radius_formal_primitive (fun n => ?_), ?_,
    Real.summable_one_div_nat_pow.mpr (by decide)⟩
  · rw [sq, div_div]
  · exact fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h)

-- The factorial series has radius zero; its primitive still has radius zero.
example (b : ℕ → ℝ) (hb : ∀ n, b (n + 1) = (n.factorial : ℝ) / ((n + 1 : ℕ) : ℝ)) :
    (ofScalars ℝ b).radius = 0 := by
  rw [ofScalars_radius_formal_primitive (c := fun n => (n.factorial : ℝ)) hb]
  apply ofScalars_radius_eq_zero_of_tendsto
  refine (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
  change ((n + 1 : ℕ) : ℝ) = ‖(↑(n + 1).factorial : ℝ)‖ / ‖(↑n.factorial : ℝ)‖
  simp [Nat.factorial_succ, Nat.factorial_ne_zero, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

-- The derivative of a finitely supported series has infinite radius, also when only the
-- constant coefficient survives in the original series.
example (c : ℕ → ℝ) (hc : ∀ᶠ n in atTop, c n = 0) :
    (ofScalars ℝ (fun n => ((n + 1 : ℕ) : ℝ) * c (n + 1))).radius = ⊤ := by
  rw [ofScalars_radius_formal_derivative]
  apply radius_eq_top_of_eventually_eq_zero
  filter_upwards [hc] with n hn using ofScalars_eq_zero_of_scalar_zero ℝ hn
