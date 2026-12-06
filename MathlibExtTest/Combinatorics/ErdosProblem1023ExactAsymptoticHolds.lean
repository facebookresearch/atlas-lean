/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1023ExactAsymptoticHolds
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the exact asymptotic in Erdős Problem 1023

The exact asymptotic implies convergence to the same positive constant after
normalization along both the even and odd ground-set sizes.

Source: Erdős Problems #1023, https://www.erdosproblems.com/1023;
Erdős Problems #447 (Kleitman [Kl71]), https://www.erdosproblems.com/447.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1023`.
-/

namespace MathlibExtTest.Combinatorics.ErdosProblem1023ExactAsymptoticHolds

open Filter
open scoped Asymptotics
open MathlibExt.Combinatorics.ErdosProblem1023Wanted

private lemma normalized_tendsto (c : ℝ) (hc : 0 < c)
    (h : (fun n : ℕ => (F n : ℝ)) ~[atTop]
      (fun n : ℕ => c * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ))) :
    Tendsto (fun n : ℕ => (F n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) / 2 ^ n)
      atTop (nhds c) := by
  have hnonzero : ∀ᶠ n : ℕ in atTop,
      c * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_ne_zero (mul_ne_zero hc.ne' (pow_ne_zero _ (by norm_num)))
      (Real.rpow_pos_of_pos hn' _).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hnonzero).mp h
  have hprod : Tendsto
      (fun n : ℕ => c * ((F n : ℝ) / (c * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ))))
      atTop (nhds c) := by
    simpa only [Pi.div_apply, mul_one] using hratio.const_mul c
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnPow := (Real.rpow_pos_of_pos hn' (1 / 2 : ℝ)).ne'
  have htwo : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hc.ne', hnPow, htwo]

example : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => (F (2 * n) : ℝ) * (2 * n : ℝ) ^ (1 / 2 : ℝ) / 2 ^ (2 * n))
      atTop (nhds c) ∧
    Tendsto (fun n : ℕ => (F (2 * n + 1) : ℝ) *
      (2 * n + 1 : ℝ) ^ (1 / 2 : ℝ) / 2 ^ (2 * n + 1)) atTop (nhds c) := by
  obtain ⟨c, hc, h⟩ := exactAsymptotic_holds
  have hlim := normalized_tendsto c hc h
  have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 1; omega) tendsto_id
  refine ⟨c, hc, ?_, ?_⟩
  · simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using hlim.comp heven
  · simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using hlim.comp hodd

end MathlibExtTest.Combinatorics.ErdosProblem1023ExactAsymptoticHolds
