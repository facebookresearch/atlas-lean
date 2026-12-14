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

/-- The formal square root of a real polynomial with constant coefficient `1`, normalized to
have constant coefficient `1`. -/
noncomputable def polynomialSqrtSeries (p : Polynomial ℝ) : PowerSeries ℝ :=
  (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)).subst ((p : PowerSeries ℝ) - 1)

/-- The canonical polynomial square root squares to the polynomial. -/
theorem polynomialSqrtSeries_sq (p : Polynomial ℝ) (hp0 : p.eval 0 = 1) :
    polynomialSqrtSeries p ^ 2 = (p : PowerSeries ℝ) := by
  let u : PowerSeries ℝ := (p : PowerSeries ℝ) - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    simp [u, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hp0]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hB : (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)) ^ 2 =
      1 + PowerSeries.X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    norm_num
    simpa using (PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1)
  change (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)).subst u ^ 2 = _
  rw [← PowerSeries.subst_pow hu, hB]
  simp [PowerSeries.subst_add hu, PowerSeries.subst_X hu, u]

/-- The canonical polynomial square root has constant coefficient `1`. -/
theorem polynomialSqrtSeries_constantCoeff (p : Polynomial ℝ) (hp0 : p.eval 0 = 1) :
    PowerSeries.constantCoeff (polynomialSqrtSeries p) = 1 := by
  let u : PowerSeries ℝ := (p : PowerSeries ℝ) - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    simp [u, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hp0]
  simp only [polynomialSqrtSeries, u]
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hu0]
  simp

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
  induction d with
  | zero => norm_num [Nat.centralBinom]
  | succ d ih =>
      have hchoose := Ring.choose_smul_choose (1 / 2 : ℝ) (show 1 ≤ d + 2 by omega)
      simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        Ring.choose_one_right, Nat.add_sub_cancel] at hchoose
      have hchoose' : Ring.choose (1 / 2 : ℝ) (d + 2) =
          (-(2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 2))) *
            Ring.choose (1 / 2 : ℝ) (d + 1) := by
        apply (eq_div_iff (by positivity : (2 * ((d : ℝ) + 2)) ≠ 0)).2
        linear_combination 2 * hchoose
      have hcentral : ((d : ℝ) + 2) * ((d + 2).centralBinom : ℝ) =
          2 * (2 * (d : ℝ) + 3) * ((d + 1).centralBinom : ℝ) := by
        have h := Nat.succ_mul_centralBinom_succ (d + 1)
        exact_mod_cast h
      rw [hchoose', pow_succ]
      calc
        4 ^ (d + 1) * 4 *
              (-(2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 2)) *
                Ring.choose (1 / 2 : ℝ) (d + 1)) =
            (4 ^ (d + 1) * Ring.choose (1 / 2 : ℝ) (d + 1)) *
              (-(2 * (d : ℝ) + 1) * 2 / ((d : ℝ) + 2)) := by ring
        _ = ((-1 : ℝ) ^ d * ((d + 1).centralBinom : ℝ) /
              (2 * (d : ℝ) + 1)) *
              (-(2 * (d : ℝ) + 1) * 2 / ((d : ℝ) + 2)) := by rw [ih]
        _ = (-1 : ℝ) ^ (d + 1) * ((d + 2).centralBinom : ℝ) /
              (2 * ((d + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          have h₁ : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
          have h₂ : (d : ℝ) + 2 ≠ 0 := by positivity
          have h₃ : 2 * (d : ℝ) + 3 ≠ 0 := by positivity
          field_simp
          rw [pow_succ]
          linear_combination -2 * hcentral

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

/-- The coefficients of `sqrtOneSubSeries ρ` have the universal square-root asymptotic. -/
theorem coeff_sqrtOneSubSeries_isEquivalent (ρ : ℝ) (hρ : 0 < ρ) :
    (fun n : ℕ => PowerSeries.coeff n (sqrtOneSubSeries ρ)) ~[atTop]
      fun n : ℕ => -(1 / (2 * Real.sqrt Real.pi)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * ρ⁻¹ ^ n := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hcat := MetaMathlibExt.tendsto_catalan_mul_nat_sqrt_div_four_pow
  have hlin : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) - 1))
      atTop (nhds 1) := by
    have hnum : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add_const_right 1).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
    have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) - 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).sub_const 1
    convert hnum.atTop_div hden using 1 <;> norm_num
  have hlim := hcat.mul hlin
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [coeff_sqrtOneSubSeries_succ]
  have hnpos : (0 : ℝ) < d + 1 := by positivity
  have hρpow : ρ⁻¹ ^ (d + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hρ.ne')
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hn32 : ((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
      ((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (Real.pi * ((d + 1 : ℕ) : ℝ)) =
      Real.sqrt Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul Real.pi_pos.le]
  have hpowneg : (((d + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
      (((d + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hnpos.le]
  rw [hpowneg, hn32, hsqrt]
  have hn0 : (((d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hsqrtn0 : Real.sqrt (((d + 1 : ℕ) : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.2 hnpos.ne'
  field_simp
  rw [Nat.succ_mul_catalan_eq_centralBinom]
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

/-- Bender transfer through the square-root singular factor. If `A` has radius strictly larger
than `ρ` and `A(ρ) ≠ 0`, then the coefficients of
`A(X) √(1 - X / ρ)` have the expected `n⁻³ᐟ² ρ⁻ⁿ` asymptotic. -/
theorem bender_sqrtOneSub_coefficient_asymptotic
    (a : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρrad : ENNReal.ofReal ρ < (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (haρ : FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ ≠ 0) :
    (fun n : ℕ => PowerSeries.coeff n
      (PowerSeries.mk a * sqrtOneSubSeries ρ)) ~[atTop]
      fun n : ℕ =>
        FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ *
          (-(1 / (2 * Real.sqrt Real.pi)) *
            (n : ℝ) ^ (-(3 / 2 : ℝ)) * ρ⁻¹ ^ n) := by
  let ρnn : NNReal := ⟨ρ, hρ.le⟩
  have hbnz : ∀ᶠ n : ℕ in atTop,
      PowerSeries.coeff n (sqrtOneSubSeries ρ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [coeff_sqrtOneSubSeries_succ]
    have hc : (((d + 1).centralBinom : ℝ)) ≠ 0 := by
      exact_mod_cast Nat.centralBinom_ne_zero (d + 1)
    positivity
  have hb :=
    BenderProductCoefficient.bender_product_coefficient_asymptotic_general
      a (fun n => PowerSeries.coeff n (sqrtOneSubSeries ρ))
      (FormalMultilinearSeries.ofScalars ℝ a).radius ρnn rfl
      (by simpa [ρnn] using hρrad) hbnz
      (by simpa [ρnn] using tendsto_coeff_sqrtOneSubSeries_ratio ρ hρ)
      (by simpa [ρnn] using haρ)
  have hs := coeff_sqrtOneSubSeries_isEquivalent ρ hρ
  have hc : (fun _n : ℕ => FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ) ~[atTop]
      (fun _n : ℕ => FormalMultilinearSeries.ofScalarsSum (E := ℝ) a ρ) :=
    Asymptotics.IsEquivalent.refl
  exact hb.trans (hc.mul hs)

end

end MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer
