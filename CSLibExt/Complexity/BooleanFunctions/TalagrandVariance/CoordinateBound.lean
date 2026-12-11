/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.TalagrandVariance.Elementary
public import MathlibExt.Probability.Hypercontractivity.QNormInterpolation
public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion

/-!
# The single-function bound behind Talagrand's variance inequality

For `g : {-1, 1}ⁿ → ℝ`, with `L = log (‖g‖₂ / ‖g‖₁) ≥ 0`,
`∑_{S ≠ ∅} ĝ(S)² / |S| ≤ 5 ‖g‖₂² / (1 + L)`. Split each weight `1 / |S|` with
`Cslib.TalagrandVariance.one_div_le_two_div_add_mul_half_pow`; the part `2 / (1 + L)` costs at
most `2 ‖g‖₂² / (1 + L)` by Parseval, and the part `√2 · 2^{L/2} · 2^{-|S|}` costs at most
`√2 · 2^{L/2} Stab_{1/2}[g] ≤ √2 · 2^{L/2} ‖g‖_{3/2}² ≤ √2 · 2^{L/2} e^{-2L/3} ‖g‖₂²
≤ 3 ‖g‖₂² / (1 + L)` by hypercontractivity (`BooleanCube.boolNoiseStab_le_bnt_qnorm_sq`) and
interpolation (`StatMech.Probability.bnt_qnorm_three_halves_sq_le`). When `g = 0` both sides
vanish.

## Main results

* `Cslib.TalagrandVariance.sum_sq_div_card_le`: the bound above.
-/

@[expose] public section

namespace Cslib.TalagrandVariance

open BooleanCube StatMech.Probability
open scoped BigOperators

variable {n : ℕ}

/-- For `0 ≤ a ≤ b`, `L = log (b / a) ≥ 0` and `a^{2/3} b^{4/3} ≤ b² e^{-2L/3}` (equality when
`a > 0`; when `a = 0`, `L = 0` and the left side vanishes). -/
private theorem log_nonneg_and_rpow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ Real.log (b / a) ∧
      a ^ ((2 : ℝ) / 3) * b ^ ((4 : ℝ) / 3) ≤ b ^ 2 * Real.exp (-(2 * Real.log (b / a) / 3)) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [div_zero, Real.log_zero, Real.zero_rpow (by norm_num), zero_mul]
    exact ⟨le_rfl, by positivity⟩
  · have hb : 0 < b := ha'.trans_le hab
    refine ⟨Real.log_nonneg ((le_div_iff₀ ha').mpr (by linarith)), le_of_eq ?_⟩
    have hb2 : b ^ 2 = Real.exp (2 * Real.log b) := by
      rw [two_mul, Real.exp_add, Real.exp_log hb, sq]
    rw [Real.rpow_def_of_pos ha', Real.rpow_def_of_pos hb, Real.log_div hb.ne' ha'.ne', hb2,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- **Single-function form of Talagrand's bound.** For `g : {-1, 1}ⁿ → ℝ`,
`∑_{S ≠ ∅} ĝ(S)² / |S| ≤ 5 ‖g‖₂² / (1 + log (‖g‖₂ / ‖g‖₁))`, with the uniform norms. -/
theorem sum_sq_div_card_le (g : BoolCube n → ℝ) :
    ∑ S with S.Nonempty, boolFourierCoeff n g S ^ 2 / (S.card : ℝ) ≤
      5 * (bnt_qnorm 2 g ^ 2 / (1 + Real.log (bnt_qnorm 2 g / bnt_qnorm 1 g))) := by
  obtain ⟨hL0, hkey⟩ :=
    log_nonneg_and_rpow_le (bnt_qnorm_nonneg 1 g) (bnt_qnorm_one_le_two g)
  have hStab := boolNoiseStab_le_bnt_qnorm_sq (ρ := 1 / 2) (by norm_num) (by norm_num) g
  rw [boolNoiseStab_eq_sum, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hStab
  have hHyp := hStab.trans (bnt_qnorm_three_halves_sq_le g)
  have hPars : bnt_qnorm 2 g ^ 2 = ∑ S, boolFourierCoeff n g S ^ 2 := by
    rw [bnt_qnorm_two_sq, expect_sq_eq_sum_boolFourierCoeff_sq]
  set L := Real.log (bnt_qnorm 2 g / bnt_qnorm 1 g)
  set b := bnt_qnorm 2 g
  have hK : 0 ≤ Real.sqrt 2 * Real.exp (L * Real.log 2 / 2) := by positivity
  set K := Real.sqrt 2 * Real.exp (L * Real.log 2 / 2)
  have h1L : 0 < 1 + L := by linarith
  calc ∑ S with S.Nonempty, boolFourierCoeff n g S ^ 2 / (S.card : ℝ)
      ≤ ∑ S with S.Nonempty, (2 / (1 + L) * boolFourierCoeff n g S ^ 2 +
          K * ((1 / 2 : ℝ) ^ S.card * boolFourierCoeff n g S ^ 2)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hk : 1 ≤ S.card := (Finset.mem_filter.mp hS).2.card_pos
        calc boolFourierCoeff n g S ^ 2 / (S.card : ℝ)
            = boolFourierCoeff n g S ^ 2 * (1 / (S.card : ℝ)) := by ring
          _ ≤ boolFourierCoeff n g S ^ 2 * (2 / (1 + L) + K * (1 / 2 : ℝ) ^ S.card) :=
            mul_le_mul_of_nonneg_left (one_div_le_two_div_add_mul_half_pow hk hL0) (sq_nonneg _)
          _ = _ := by ring
    _ ≤ ∑ S, (2 / (1 + L) * boolFourierCoeff n g S ^ 2 +
          K * ((1 / 2 : ℝ) ^ S.card * boolFourierCoeff n g S ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
          add_nonneg (mul_nonneg (div_nonneg zero_le_two h1L.le) (sq_nonneg _))
            (mul_nonneg hK (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)))
    _ = 2 / (1 + L) * ∑ S, boolFourierCoeff n g S ^ 2 +
          K * ∑ S, (1 / 2 : ℝ) ^ S.card * boolFourierCoeff n g S ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 / (1 + L) * b ^ 2 + K * (b ^ 2 * Real.exp (-(2 * L / 3))) :=
        add_le_add (le_of_eq (by rw [hPars])) (mul_le_mul_of_nonneg_left (hHyp.trans hkey) hK)
    _ = 2 / (1 + L) * b ^ 2 + b ^ 2 * (K * Real.exp (-(2 * L / 3))) := by ring
    _ ≤ 2 / (1 + L) * b ^ 2 + b ^ 2 * (3 / (1 + L)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sqrt_two_mul_exp_le hL0) (sq_nonneg _))
    _ = 5 * (b ^ 2 / (1 + L)) := by ring

end Cslib.TalagrandVariance
