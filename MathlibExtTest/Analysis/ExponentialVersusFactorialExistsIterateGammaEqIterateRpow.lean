/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ExponentialVersusFactorialExistsIterateGammaEqIterateRpow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Tests for iterated Gamma values as power towers

The limiting seed lies in `(1, b]` and gives strict upper towers for the Gamma orbit.
Concrete tests start at `4`, using a Gamma fixed point in `(3, 4)` and bases `2` and `10`.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Theorem 10 (`jis-2025-25.2.8-thm-10`).
-/

namespace MathlibExtTest.Analysis.ExponentialVersusFactorialExistsIterateGammaEqIterateRpow

open Filter Topology

private theorem exists_strict_upper_towers {z b x : ℝ} (hz : 1 < z)
    (hΓz : Real.Gamma z = z) (hb : Real.exp (1 / Real.exp 1) < b) (hx : z < x) :
    ∃ ℓ : ℤ, ∃ N : ℕ, ∃ L : ℝ, 0 < N ∧ 1 < L ∧ L ≤ b ∧
      ∀ n ≥ N, Real.Gamma^[n] x < (fun t : ℝ => b ^ t)^[((n : ℤ) + ℓ).toNat] L := by
  obtain ⟨ℓ, N, hN, c, L, hrep, hmono, hct, _⟩ :=
    MetaMathlibExt.exists_iterate_Gamma_eq_iterate_rpow hz hΓz hb hx
  have hcL (n : ℕ) (hn : N ≤ n) : c n < L := by
    have hnext : c n < c (n + 1) :=
      hmono (by simpa only [Set.mem_Ici] using hn) (by simp only [Set.mem_Ici]; omega)
        (Nat.lt_succ_self n)
    have hle : c (n + 1) ≤ L := by
      apply ge_of_tendsto hct
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      exact hmono.monotoneOn (by simp only [Set.mem_Ici]; omega)
        (by simp only [Set.mem_Ici]; omega) hm
    exact hnext.trans_le hle
  have hLb : L ≤ b := by
    apply le_of_tendsto hct
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hrep n hn).2.2.1
  refine ⟨ℓ, N, L, hN, ((hrep N le_rfl).2.1).trans (hcL N le_rfl), hLb, ?_⟩
  intro n hn
  rw [(hrep n hn).2.2.2]
  have hb1 : 1 < b := (Real.one_lt_exp_iff.mpr (by positivity)).trans hb
  exact (Real.strictMono_rpow_of_base_gt_one hb1).iterate _ (hcL n hn)

private theorem exists_fixed_point_below_four :
    ∃ z : ℝ, 1 < z ∧ Real.Gamma z = z ∧ z < 4 := by
  have hg3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hg4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hc : ContinuousOn (fun t : ℝ => Real.Gamma t - t) (Set.Icc 3 4) :=
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by
      intro t ht
      simp only [Set.mem_Ioi, Set.mem_Icc] at ht ⊢
      linarith)).sub continuousOn_id
  obtain ⟨z, hz, hfixed⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hc
    (by simp only [Set.mem_Icc, hg3, hg4]; norm_num :
      (0 : ℝ) ∈ Set.Icc (Real.Gamma 3 - 3) (Real.Gamma 4 - 4))
  change Real.Gamma z - z = 0 at hfixed
  have hz4 : z < 4 := by
    rcases eq_or_lt_of_le hz.2 with heq | hlt
    · subst z
      rw [hg4] at hfixed
      norm_num at hfixed
    · exact hlt
  exact ⟨z, by have h := hz.1; linarith, sub_eq_zero.mp hfixed, hz4⟩

private theorem threshold_lt_two : Real.exp (1 / Real.exp 1) < 2 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mp
  have hinv : 1 / Real.exp 1 < (1 / 2 : ℝ) := by
    apply (div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr
    linarith [Real.exp_one_gt_two]
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hlog
  exact hinv.trans_le hlog

@[expose] public section

example : ∃ ℓ : ℤ, ∃ N : ℕ, ∃ L : ℝ, 0 < N ∧ 1 < L ∧ L ≤ 2 ∧
    ∀ n ≥ N, Real.Gamma^[n] 4 < (fun t : ℝ => 2 ^ t)^[((n : ℤ) + ℓ).toNat] L := by
  obtain ⟨z, hz, hΓz, hz4⟩ := exists_fixed_point_below_four
  exact exists_strict_upper_towers hz hΓz threshold_lt_two hz4

example : ∃ ℓ : ℤ, ∃ N : ℕ, ∃ L : ℝ, 0 < N ∧ 1 < L ∧ L ≤ 10 ∧
    ∀ n ≥ N, Real.Gamma^[n] 4 < (fun t : ℝ => 10 ^ t)^[((n : ℤ) + ℓ).toNat] L := by
  obtain ⟨z, hz, hΓz, hz4⟩ := exists_fixed_point_below_four
  exact exists_strict_upper_towers hz hΓz (threshold_lt_two.trans (by norm_num)) hz4

end

end MathlibExtTest.Analysis.ExponentialVersusFactorialExistsIterateGammaEqIterateRpow
