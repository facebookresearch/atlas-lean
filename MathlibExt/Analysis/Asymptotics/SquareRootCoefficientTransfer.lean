/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.RingTheory.PowerSeries.Binomial
public import MathlibExt.Analysis.Asymptotics.BenderProductCoefficient
public import MathlibExt.Analysis.Asymptotics.CatalanAsymptoticExpansion

/-!
# Square-root coefficient transfer

This file supplies the elementary singular factor used in square-root singularity analysis.  For
`ρ > 0`, `sqrtOneSubSeries ρ` is the formal branch of `√(1 - X / ρ)` with constant coefficient
`1`.  Its coefficients have the classical `n⁻³ᐟ² ρ⁻ⁿ` asymptotic, and Bender's product lemma then
transfers that asymptotic through a factor analytic on a larger disk.
-/

open Filter
open scoped ENNReal Topology

namespace MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer

@[expose] public section

/-- The formal square root of `1 - X / ρ` with constant coefficient `1`. -/
noncomputable def sqrtOneSubSeries (ρ : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale (-ρ⁻¹) (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ))

/-- The defining square identity for `sqrtOneSubSeries`. -/
theorem sqrtOneSubSeries_sq (ρ : ℝ) :
    sqrtOneSubSeries ρ ^ 2 = 1 - PowerSeries.C ρ⁻¹ * PowerSeries.X := by
  let B : PowerSeries ℝ := PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)
  have hB : B ^ 2 = 1 + PowerSeries.X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    norm_num [B]
    simpa using (PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  have h := congrArg (PowerSeries.rescale (-ρ⁻¹)) hB
  simpa only [sqrtOneSubSeries, B, map_pow, map_add, map_one, PowerSeries.rescale_X,
    map_neg, map_inv₀, map_one, neg_mul, one_mul, ← sub_eq_add_neg] using h

/-- A closed form for the positive-half binomial coefficient. -/
private theorem four_pow_mul_choose_pos_half_succ (d : ℕ) :
    (4 : ℝ) ^ (d + 1) * Ring.choose (1 / 2 : ℝ) (d + 1) =
      (-1) ^ d * ((d + 1).centralBinom : ℝ) / (2 * (d : ℝ) + 1) := by
  have h := Ring.choose_smul_choose (1 / 2 : ℝ) (show 1 ≤ d + 1 by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ, Ring.choose_one_right,
    Nat.cast_zero, zero_add, Nat.add_sub_cancel] at h
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring] at h
  have hc : ((d : ℝ) + 1) * ((d + 1).centralBinom : ℝ) =
      2 * (2 * (d : ℝ) + 1) * (d.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ d
  have hneg : (4 : ℝ) ^ d * Ring.choose (-(1 / 2 : ℝ)) d =
      (-1) ^ d * (d.centralBinom : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hr := Ring.choose_smul_choose (-(1 / 2 : ℝ)) (show 1 ≤ d + 1 by omega)
      simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ, Ring.choose_one_right,
        Nat.cast_zero, zero_add, Nat.add_sub_cancel] at hr
      rw [show -(1 / 2 : ℝ) - d = -(2 * (d : ℝ) + 1) / 2 by ring] at hr
      rw [pow_succ, ih, pow_succ]
      have hdc : (d.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero d
      have hden : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      linear_combination -4 * hc
  have hchoose : Ring.choose (1 / 2 : ℝ) (d + 1) =
      (1 / 2) / (d + 1) * Ring.choose (-(1 / 2 : ℝ)) d := by
    have hd : (d + 1 : ℝ) ≠ 0 := by positivity
    apply (mul_left_cancel₀ hd)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  rw [hchoose, pow_succ, hneg]
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  have hden : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  linear_combination hc

/-- Coefficients of `sqrtOneSubSeries` after the constant term. -/
theorem coeff_sqrtOneSubSeries_succ (ρ : ℝ) (d : ℕ) :
    PowerSeries.coeff (d + 1) (sqrtOneSubSeries ρ) =
      -((d + 1).centralBinom : ℝ) /
        ((4 : ℝ) ^ (d + 1) * (2 * (d : ℝ) + 1)) * ρ⁻¹ ^ (d + 1) := by
  simp only [sqrtOneSubSeries, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, neg_pow]
  have hfour : (4 : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hchoose := four_pow_mul_choose_pos_half_succ d
  apply (mul_left_cancel₀ hfour)
  rw [mul_assoc, hchoose]
  field_simp
  rw [← pow_add]
  simp only [Nat.add_self, pow_succ, Even.neg_one_pow, one_mul]
  ring

/-- The consecutive-coefficient ratio of the square-root singular factor tends to `ρ`. -/
theorem tendsto_coeff_sqrtOneSubSeries_ratio (ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto
      (fun n : ℕ =>
        PowerSeries.coeff (n - 1) (sqrtOneSubSeries ρ) /
          PowerSeries.coeff n (sqrtOneSubSeries ρ))
      atTop (nhds ρ) := by
  have hrat : Tendsto (fun n : ℕ =>
      2 * (n : ℝ) / (2 * (n : ℝ) - 3)) atTop (nhds 1) := by
    convert (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2) |>.sub_const 3) using 1 <;>
      norm_num
  have h := tendsto_const_nhds.mul hrat
  convert h using 1
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + d - 1 = d + 1 by omega,
    coeff_sqrtOneSubSeries_succ, coeff_sqrtOneSubSeries_succ]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hc1 : (((d + 1).centralBinom : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (d + 1)
  have hc2 : (((d + 2).centralBinom : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (d + 2)
  have hrec : ((d + 2 : ℕ) : ℝ) * ((d + 2).centralBinom : ℝ) =
      2 * (2 * ((d + 1 : ℕ) : ℝ) + 1) * ((d + 1).centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (d + 1)
  push_cast at hrec ⊢
  field_simp
  linear_combination 4 * ρ * hrec

end

end MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer
