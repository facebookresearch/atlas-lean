/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Asymptotics.FloorRescaledExponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests for the fractional-part correction -/

open Asymptotics Filter
open scoped Topology
open MathlibExt.Asymptotics.FloorRescaling

namespace MathlibExtTest.FloorRescaling

private theorem half_scale : (3 / 2 : ℝ) = Real.log (1 / 8) / Real.log (1 / 4) := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num,
    show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
    Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
  push_cast
  field_simp [h2.ne'] <;> ring

private theorem geometric_profile (x : ℝ) :
    (fun n : ℕ => x ^ n) ~[atTop] profile 1 0 (1 / x) := by
  have h : profile 1 0 (1 / x) = (fun n : ℕ => x ^ n) := by
    funext n
    simp [profile, one_div, inv_pow]
  rw [h] <;> apply IsEquivalent.refl

private noncomputable def raw (n : ℕ) : ℝ := (8 : ℝ) ^ n / (4 : ℝ) ^ ⌊(3 / 2 : ℝ) * n⌋₊

-- Use the public limit on the same two sequences whose uncorrected ratio oscillates below.
example : Tendsto (fun n : ℕ => raw n * (1 / 4 : ℝ) ^
    ((3 / 2 : ℝ) * n - (⌊(3 / 2 : ℝ) * n⌋₊ : ℝ))) atTop (𝓝 1) := by
  simpa only [raw, div_one, Real.rpow_zero, mul_one] using
    tendsto_corrected_ratio (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one half_scale (geometric_profile 8) (geometric_profile 4)

private theorem raw_even (k : ℕ) : raw (2 * k) = 1 := by
  have hm : ⌊(3 / 2 : ℝ) * ((2 * k : ℕ) : ℝ)⌋₊ = 3 * k := by
    rw [show (3 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) = ((3 * k : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast]
  rw [raw, hm, pow_mul, pow_mul]
  norm_num <;> field_simp

private theorem raw_odd (k : ℕ) : raw (2 * k + 1) = 2 := by
  have hm : ⌊(3 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ)⌋₊ = 3 * k + 1 := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor <;> linarith
  rw [raw, hm]
  apply (div_eq_iff (by positivity : (4 : ℝ) ^ (3 * k + 1) ≠ 0)).2
  simp only [pow_succ, pow_mul]
  norm_num <;> ring

example : ¬ ∃ L : ℝ, Tendsto raw atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have he : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => show id k ≤ 2 * k from (by change k ≤ 2 * k; omega)) tendsto_id
  have ho : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => show id k ≤ 2 * k + 1 from
      (by change k ≤ 2 * k + 1; omega)) tendsto_id
  have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, raw_even] using hL.comp he
  have h₂ : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, raw_odd] using hL.comp ho
  have e : L = 1 := tendsto_nhds_unique h₁ tendsto_const_nhds
  have o : L = 2 := tendsto_nhds_unique h₂ tendsto_const_nhds
  linarith

-- Integral scale, nonzero polynomial exponent and unequal leading coefficients:
-- the constant is (6/3) * 2² = 8, not its reciprocal.
example {f g : ℕ → ℝ} (hf : f ~[atTop] profile 6 2 (1 / 16))
    (hg : g ~[atTop] profile 3 2 (1 / 4)) :
    Tendsto (fun n : ℕ => f n / g (2 * n)) atTop (𝓝 8) := by
  have hk : ((2 : ℕ) : ℝ) = Real.log (1 / 16) / Real.log (1 / 4) := by
    have h4 := Real.log_neg (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.log_pow]
    field_simp [h4.ne] <;> ring
  have H := tendsto_integer_ratio (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hk hf hg
  convert H using 1 <;> norm_num

-- The sampled root uses the original index, not the floor.
example : (∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < raw n ∧ raw n < 8) ∧
    Tendsto (fun n : ℕ => ((4 : ℝ) ^ ⌊(3 / 2 : ℝ) * n⌋₊) ^ ((1 : ℝ) / n)) atTop (𝓝 8) := by
  constructor
  · have H := eventually_ratio_bounds (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
      (by norm_num) zero_lt_one zero_lt_one half_scale (geometric_profile 8) (geometric_profile 4)
    filter_upwards [H] with n hn
    have hp := hn.2
    norm_num [raw] at hp ⊢ <;> exact hp
  · have H := (tendsto_roots (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one half_scale (geometric_profile 8) (geometric_profile 4)).2
    convert H using 1 <;> norm_num

-- A zero initial denominator is allowed; eventual positivity comes from equivalence.
example : ∀ᶠ n : ℕ in atTop,
    0 < (if ⌊(3 / 2 : ℝ) * n⌋₊ = 0 then (0 : ℝ) else 4 ^ ⌊(3 / 2 : ℝ) * n⌋₊) := by
  let g (m : ℕ) : ℝ := if m = 0 then 0 else 4 ^ m
  have he : g ~[atTop] (fun m : ℕ => (4 : ℝ) ^ m) := by
    apply isEquivalent_of_tendsto_one
    change Tendsto (fun m : ℕ => g m / (4 : ℝ) ^ m) atTop (𝓝 1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    simp [g, hm.ne', (pow_pos (by norm_num : (0 : ℝ) < 4) m).ne']
  have H := eventually_ratio_bounds (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
    (by norm_num) zero_lt_one zero_lt_one half_scale (geometric_profile 8)
    (he.trans (geometric_profile 4))
  exact H.mono fun _ hn => hn.1

end MathlibExtTest.FloorRescaling
