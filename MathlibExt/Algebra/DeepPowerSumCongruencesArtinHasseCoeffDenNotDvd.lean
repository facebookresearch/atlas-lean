/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.PowerSeries.Substitution
import MathlibExt.Algebra.DeepPowerSumCongruences.ArtinHasse

/-!
# The Artin–Hasse exponential has `p`-integral coefficients

For a prime `p`, the Artin–Hasse exponential `F(z) = exp(∑_{j ≥ 0} z^{p^j} / p^j)` agrees through
degree `N` with the finite product of the series `(1 - z^d)^{-μ(d) / d}` over `1 ≤ d ≤ N` with
`p ∤ d` (`artinHasse_eq_prod_one_sub_pow`). Each factor has `p`-integral coefficients: its
`d`-th power has integer coefficients, from which `p`-integrality descends because `d` is prime
to `p`. Hence every coefficient of `F`, written in lowest terms, has a denominator not divisible
by `p` (`artinHasse_coeff_den_not_dvd`).

## References

Statements from Samuele Anni, Alexandru Ghitza and Anna Medvedovsky, *Elementary Symmetric
Functions and Deep Power-Sum Congruences*, INTEGERS 24 (2024), Article A46 (arXiv `2207.07108`,
TeX source read), Corollary 29.
-/

namespace MetaMathlibExt

open Finset PowerSeries

private theorem pInt_add {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : 0 ≤ padicValRat p q) (hr : 0 ≤ padicValRat p r) :
    0 ≤ padicValRat p (q + r) := by
  by_cases hqr : q + r = 0
  · simp [hqr]
  · exact le_trans (le_min hq hr) (padicValRat.min_le_padicValRat_add hqr)

private theorem pInt_mul {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : 0 ≤ padicValRat p q) (hr : 0 ≤ padicValRat p r) :
    0 ≤ padicValRat p (q * r) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · by_cases hr0 : r = 0
    · simp [hr0]
    · rw [padicValRat.mul hq0 hr0]
      exact add_nonneg hq hr

private theorem pInt_neg {p : ℕ} {q : ℚ} (hq : 0 ≤ padicValRat p q) :
    0 ≤ padicValRat p (-q) := by
  rw [padicValRat.neg]
  exact hq

private theorem pInt_sub {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : 0 ≤ padicValRat p q) (hr : 0 ≤ padicValRat p r) :
    0 ≤ padicValRat p (q - r) := by
  rw [sub_eq_add_neg]
  exact pInt_add hq (pInt_neg hr)

private theorem pInt_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ padicValRat p (f i)) :
    0 ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
      rw [Finset.sum_insert hxt]
      exact pInt_add (hf _ (Finset.mem_insert_self x t)) (ih fun i hi => hf i
        (Finset.mem_insert_of_mem hi))

private theorem pInt_natCast {p : ℕ} (n : ℕ) : 0 ≤ padicValRat p (n : ℚ) :=
  zero_le_padicValRat_of_nat n

private theorem pInt_div_of_not_dvd {p d : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : 0 ≤ padicValRat p q) (hd0 : d ≠ 0) (hpd : ¬ p ∣ d) :
    0 ≤ padicValRat p (q / (d : ℚ)) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
    rw [padicValRat.div hq0 hdQ, padicValRat.of_nat]
    have hmult : multiplicity p d = 0 := by
      by_contra h
      exact hpd ((dvd_iff_multiplicity_ne_zero hd0).mpr h)
    rw [hmult, Nat.cast_zero, sub_zero]
    exact hq

private theorem den_not_dvd_of_pInt {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : 0 ≤ padicValRat p q) : ¬ p ∣ q.den := by
  have hp : p.Prime := Fact.out
  rw [padicValRat.multiplicity_sub_multiplicity] at hq
  intro hdiv
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hnum
    have h1 : p ∣ q.num.natAbs := by
      have h := (Int.natAbs_dvd_natAbs).mpr hnum
      rwa [Int.natAbs_natCast] at h
    have h2 : p ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd h1 hdiv
    rw [Nat.Coprime.gcd_eq_one q.reduced] at h2
    exact hp.ne_one (Nat.dvd_one.mp h2)
  have hmult0 : multiplicity (p : ℤ) q.num = 0 := multiplicity_eq_zero_of_not_dvd hnum
  rw [hmult0, Nat.cast_zero, zero_sub] at hq
  have hden0 : multiplicity p q.den = 0 := by
    by_contra h
    have hpos : (0 : ℤ) < multiplicity p q.den := by exact_mod_cast Nat.pos_of_ne_zero h
    omega
  exact ((dvd_iff_multiplicity_ne_zero q.den_nz).mp hdiv) hden0

-- Adapted from the private helper `subst_exp_add` in
-- `MathlibExt.Algebra.DeepPowerSumCongruences.PowerSumExp`, specialized to `ℚ`; the original is
-- `private`, so it cannot be referenced here.
private theorem subst_exp_add {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f + g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  -- Prove the identity in two formal variables, then substitute the given series.
  let x : Fin 2 → MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X
  have hxy : (exp ℚ).subst (x 0 + x 1) = (exp ℚ).subst (x 0) * (exp ℚ).subst (x 1) := by
    ext e
    rw [PowerSeries.coeff_subst_X_zero_add_X_one,
      PowerSeries.coeff_subst_X_zero_subst_mul_X_one]
    simp only [coeff_exp, Algebra.algebraMap_self_apply]
    have h : ((e 0 + e 1).choose (e 0) : ℚ) * (e 0).factorial * (e 1).factorial =
        (e 0 + e 1).factorial := by
      exact_mod_cast (show (e 0 + e 1).choose (e 0) * (e 0).factorial * (e 1).factorial =
        (e 0 + e 1).factorial by
        simpa only [Nat.add_sub_cancel_left] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1)))
    field_simp
    exact h
  let inputs : Fin 2 → PowerSeries ℚ := ![f, g]
  have hinputs : MvPowerSeries.HasSubst inputs :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by
      intro i
      fin_cases i
      · exact hf
      · exact hg)
  have hx (i : Fin 2) : HasSubst (x i) := .X i
  have hsum : HasSubst (x 0 + x 1) := .of_constantCoeff_zero (by simp [x])
  have hcomp {z : MvPowerSeries (Fin 2) ℚ} (hz : HasSubst z) :
      MvPowerSeries.subst inputs ((exp ℚ).subst z) =
        (exp ℚ).subst (MvPowerSeries.subst inputs z) :=
    MvPowerSeries.subst_comp_subst_apply hz.const hinputs _
  have h := congrArg (MvPowerSeries.substAlgHom (R := ℚ) hinputs) hxy
  rw [map_mul] at h
  simp only [MvPowerSeries.substAlgHom_apply] at h
  rw [hcomp hsum, hcomp (hx 0), hcomp (hx 1), MvPowerSeries.subst_add hinputs] at h
  simpa [x, inputs, MvPowerSeries.subst_X hinputs] using h

private theorem subst_pow_exp {L : PowerSeries ℚ} (hL : HasSubst L) (d : ℕ) :
    ((exp ℚ).subst L) ^ d = (exp ℚ).subst ((d : ℚ) • L) := by
  rw [(subst_pow hL _ _).symm, exp_pow_eq_rescale_exp, rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (HasSubst.smul_X' _) hL _, subst_smul hL, subst_X hL]

private theorem subst_one {a : PowerSeries ℚ} (ha : HasSubst a) :
    subst a (1 : PowerSeries ℚ) = 1 := by
  rw [← coe_substAlgHom ha, map_one]

private def geomLog (d : ℕ) : PowerSeries ℚ :=
  mk fun m => if m ≠ 0 ∧ d ∣ m then ((m / d : ℕ) : ℚ)⁻¹ else 0

private def logOneSub : PowerSeries ℚ :=
  mk fun n => if n = 0 then 0 else -((n : ℚ))⁻¹

private def geomPow (d : ℕ) : PowerSeries ℚ :=
  mk fun n => if d ∣ n then (1 : ℚ) else 0

private theorem coeff_geomLog (d m : ℕ) :
    coeff m (geomLog d) = if m ≠ 0 ∧ d ∣ m then ((m / d : ℕ) : ℚ)⁻¹ else 0 :=
  coeff_mk _ _

private theorem coeff_logOneSub (n : ℕ) :
    coeff n logOneSub = if n = 0 then 0 else -((n : ℚ))⁻¹ :=
  coeff_mk _ _

private theorem coeff_geomPow (d n : ℕ) :
    coeff n (geomPow d) = if d ∣ n then (1 : ℚ) else 0 :=
  coeff_mk _ _

private theorem hasSubst_neg_X : HasSubst (-X : PowerSeries ℚ) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private theorem constantCoeff_geomLog (d : ℕ) : constantCoeff (geomLog d) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_geomLog]

private theorem hasSubst_logOneSub : HasSubst logOneSub :=
  HasSubst.of_constantCoeff_zero' (by simp [← coeff_zero_eq_constantCoeff_apply, coeff_logOneSub])

private theorem logOneSub_eq_subst : logOneSub = subst (-X) (log ℚ) := by
  have hneg : (-X : PowerSeries ℚ) = (-1 : ℚ) • X := by simp
  ext n
  rw [hneg, ← rescale_eq_subst, coeff_rescale, coeff_log, Algebra.algebraMap_self_apply,
    coeff_logOneSub]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [ite_eq_right hn]
    have hneg2 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1) = -1 := by
      rw [← pow_add, show n + (n + 1) = 2 * n + 1 by ring, pow_add, pow_mul,
        show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow, pow_one, one_mul]
    rw [div_eq_mul_inv, ← mul_assoc, hneg2]
    ring

private theorem neg_geomLog_eq_subst (d : ℕ) (hd : d ≠ 0) :
    -geomLog d = subst ((X : PowerSeries ℚ) ^ d) logOneSub := by
  ext m
  rw [coeff_subst_X_pow hd, Algebra.algebraMap_self_apply]
  by_cases hm0 : m = 0
  · subst hm0
    rw [map_neg, coeff_geomLog, coeff_logOneSub]
    simp
  · by_cases hdm : d ∣ m
    · rw [ite_eq_left hdm]
      have hmd0 : m / d ≠ 0 := by
        intro h
        apply hm0
        have hdiv := Nat.mul_div_cancel' hdm
        rw [h, mul_zero] at hdiv
        exact hdiv.symm
      rw [coeff_logOneSub, ite_eq_right hmd0, map_neg, coeff_geomLog, ite_eq_left ⟨hm0, hdm⟩]
    · rw [ite_eq_right hdm, map_neg, coeff_geomLog, ite_eq_right (fun h => hdm h.2)]
      simp

private theorem subst_exp_neg_geomLog (d : ℕ) (hd : d ≠ 0) :
    (exp ℚ).subst (-geomLog d) = 1 - (X : PowerSeries ℚ) ^ d := by
  have hX : HasSubst ((X : PowerSeries ℚ) ^ d) := HasSubst.X_pow hd
  have hNX : HasSubst (-X : PowerSeries ℚ) := hasSubst_neg_X
  have hN : HasSubst logOneSub := hasSubst_logOneSub
  rw [neg_geomLog_eq_subst d hd, ← PowerSeries.subst_comp_subst_apply hN hX, logOneSub_eq_subst,
    ← PowerSeries.subst_comp_subst_apply HasSubst.log hNX, subst_exp_log]
  have e1 : subst (-X : PowerSeries ℚ) (1 + X : PowerSeries ℚ) = 1 - X := by
    rw [subst_add hNX, subst_one hNX, subst_X hNX, sub_eq_add_neg]
  rw [e1]
  have e2 : subst ((X : PowerSeries ℚ) ^ d) (1 - X : PowerSeries ℚ) = 1 - X ^ d := by
    rw [subst_sub hX, subst_one hX, subst_X hX]
  exact e2

private theorem exp_subst_zero : (exp ℚ).subst (0 : PowerSeries ℚ) = 1 := by
  have h := subst_zero_eq_C_constantCoeff (R := ℚ) (τ := Unit) (S := ℚ) (f := exp ℚ)
  rw [constantCoeff_exp] at h
  simpa using h

private theorem geomPow_eq_subst (d : ℕ) (hd : d ≠ 0) :
    geomPow d = subst ((X : PowerSeries ℚ) ^ d) (mk 1 : PowerSeries ℚ) := by
  ext n
  rw [coeff_geomPow, coeff_subst_X_pow hd, coeff_mk, Algebra.algebraMap_self_apply,
    Pi.one_apply]

private theorem mul_geomPow_one_sub_X_pow (d : ℕ) (hd : d ≠ 0) :
    geomPow d * (1 - (X : PowerSeries ℚ) ^ d) = 1 := by
  have hX : HasSubst ((X : PowerSeries ℚ) ^ d) := HasSubst.X_pow hd
  have hsub : subst ((X : PowerSeries ℚ) ^ d) ((mk 1 : PowerSeries ℚ) * (1 - X)) = 1 := by
    rw [mk_one_mul_one_sub_eq_one, subst_one hX]
  rw [subst_mul hX] at hsub
  have h1 : subst ((X : PowerSeries ℚ) ^ d) (1 - X : PowerSeries ℚ) = 1 - X ^ d := by
    rw [subst_sub hX, subst_one hX, subst_X hX]
  rw [← geomPow_eq_subst d hd, h1] at hsub
  exact hsub

private theorem subst_exp_geomLog (d : ℕ) (hd : d ≠ 0) :
    (exp ℚ).subst (geomLog d) = geomPow d := by
  have hG : constantCoeff (geomLog d) = 0 := constantCoeff_geomLog d
  have hE : (exp ℚ).subst (geomLog d) * (exp ℚ).subst (-geomLog d) = 1 := by
    rw [← subst_exp_add hG (by simp [hG]), add_neg_cancel, exp_subst_zero]
  rw [subst_exp_neg_geomLog d hd] at hE
  have hP := mul_geomPow_one_sub_X_pow d hd
  calc (exp ℚ).subst (geomLog d)
      = (exp ℚ).subst (geomLog d) * 1 := (mul_one _).symm
    _ = (exp ℚ).subst (geomLog d) * (geomPow d * (1 - X ^ d)) := by rw [hP]
    _ = geomPow d * ((exp ℚ).subst (geomLog d) * (1 - X ^ d)) := by ring
    _ = geomPow d * 1 := by rw [hE]
    _ = geomPow d := mul_one _

private theorem smul_artinHasseLog (d : ℕ) (hd : d ≠ 0) :
    (d : ℚ) • (mk fun m : ℕ => if m ≠ 0 ∧ d ∣ m then
      (-(ArithmeticFunction.moebius d : ℚ) / d) * (-(d : ℚ) / m) else 0) =
    (ArithmeticFunction.moebius d : ℚ) • geomLog d := by
  ext m
  rw [coeff_smul, coeff_smul, coeff_mk, coeff_geomLog]
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · by_cases hdm : d ∣ m
    · have hyes : m ≠ 0 ∧ d ∣ m := ⟨hm0, hdm⟩
      simp only [ite_eq_left hyes]
      have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
      have hdiv : (d : ℚ) * (((m / d : ℕ) : ℕ) : ℚ) = (m : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdm
      have hmdQ : ((((m / d : ℕ) : ℕ)) : ℚ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.div_pos
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm) (Nat.pos_of_ne_zero hd))
      rw [smul_eq_mul, smul_eq_mul]
      field_simp [hdQ, hmQ, hmdQ]
      linear_combination (ArithmeticFunction.moebius d : ℚ) * hdiv
    · have hnot : ¬ (m ≠ 0 ∧ d ∣ m) := fun h => hdm h.2
      simp only [ite_eq_right hnot, smul_zero]

private theorem hasSubst_artinHasseLog (d : ℕ) :
    HasSubst (mk fun m : ℕ => if m ≠ 0 ∧ d ∣ m then
      (-(ArithmeticFunction.moebius d : ℚ) / d) * (-(d : ℚ) / m) else 0) :=
  HasSubst.of_constantCoeff_zero' (by simp [← coeff_zero_eq_constantCoeff_apply, coeff_mk])

private theorem pInt_coeff_pow_artinHasseFactor (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) (n : ℕ) :
    0 ≤ padicValRat p (coeff n (((exp ℚ).subst (mk fun m : ℕ => if m ≠ 0 ∧ d ∣ m then
      (-(ArithmeticFunction.moebius d : ℚ) / d) * (-(d : ℚ) / m) else 0)) ^ d)) := by
  have hL : HasSubst (mk fun m : ℕ => if m ≠ 0 ∧ d ∣ m then
      (-(ArithmeticFunction.moebius d : ℚ) / d) * (-(d : ℚ) / m) else 0) :=
    hasSubst_artinHasseLog d
  rw [subst_pow_exp hL d, smul_artinHasseLog d hd]
  rcases ArithmeticFunction.moebius_eq_or d with h0 | h1 | hneg
  · have hμ : ((ArithmeticFunction.moebius d : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    rw [hμ, zero_smul, exp_subst_zero, coeff_one]
    by_cases hn : n = 0
    · rw [ite_eq_left hn]
      simp
    · rw [ite_eq_right hn]
      simp
  · have hμ : ((ArithmeticFunction.moebius d : ℤ) : ℚ) = 1 := by exact_mod_cast h1
    rw [hμ, one_smul, subst_exp_geomLog d hd, coeff_geomPow]
    by_cases hdn : d ∣ n
    · rw [ite_eq_left hdn]
      simp
    · rw [ite_eq_right hdn]
      simp
  · have hμ : ((ArithmeticFunction.moebius d : ℤ) : ℚ) = -1 := by exact_mod_cast hneg
    rw [hμ, neg_smul, one_smul, subst_exp_neg_geomLog d hd, map_sub, coeff_one, coeff_X_pow]
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ 0 = d), sub_zero]
      simp
    · by_cases hnd : n = d
      · subst hnd
        rw [ite_eq_right hn, ite_eq_left rfl, zero_sub]
        simp
      · rw [ite_eq_right hn, ite_eq_right hnd, sub_zero]
        simp

private theorem pInt_coeff_sub_one_pow_of_lt {p : ℕ} [Fact p.Prime] {G : PowerSeries ℚ}
    (n : ℕ) (IH : ∀ m, m < n → 0 ≤ padicValRat p (coeff m G))
    (hg0 : coeff 0 G = 1) (j : ℕ) (hj : 2 ≤ j) :
    ∀ (a : ℕ), a ≤ n → 0 ≤ padicValRat p (coeff a ((G - 1) ^ j)) := by
  induction j, hj using Nat.le_induction with
  | base =>
      intro a ha
      rw [pow_two, coeff_mul]
      apply pInt_sum
      intro q hq
      have hmem := mem_antidiagonal.mp hq
      have hy0 : coeff 0 (G - 1) = 0 := by
        rw [map_sub, hg0, coeff_one, ite_eq_left rfl, sub_self]
      by_cases h1 : q.1 = 0
      · rw [h1, hy0, zero_mul]
        simp
      · by_cases h2 : q.2 = 0
        · rw [h2, hy0, mul_zero]
          simp
        · have hq1 : q.1 < n := by omega
          have hq2 : q.2 < n := by omega
          have e1 : coeff q.1 (G - 1) = coeff q.1 G := by
            rw [map_sub, coeff_one, ite_eq_right h1, sub_zero]
          have e2 : coeff q.2 (G - 1) = coeff q.2 G := by
            rw [map_sub, coeff_one, ite_eq_right h2, sub_zero]
          rw [e1, e2]
          exact pInt_mul (IH _ hq1) (IH _ hq2)
  | succ j hj ih =>
      intro a ha
      rw [pow_succ, coeff_mul]
      apply pInt_sum
      intro q hq
      have hmem := mem_antidiagonal.mp hq
      have hy0 : coeff 0 (G - 1) = 0 := by
        rw [map_sub, hg0, coeff_one, ite_eq_left rfl, sub_self]
      by_cases h2 : q.2 = 0
      · have e2 : coeff q.2 (G - 1) = 0 := by rw [h2, hy0]
        rw [e2, mul_zero]
        simp
      · have hu : q.1 ≤ n := by omega
        have hY : 0 ≤ padicValRat p (coeff q.1 ((G - 1) ^ j)) := ih _ hu
        by_cases hlt : q.2 < n
        · have e2 : coeff q.2 (G - 1) = coeff q.2 G := by
            rw [map_sub, coeff_one, ite_eq_right h2, sub_zero]
          rw [e2]
          exact pInt_mul hY (IH _ hlt)
        · have hq1 : q.1 = 0 := by omega
          have h0 : coeff q.1 ((G - 1) ^ j) = 0 := by
            rw [hq1, coeff_zero_eq_constantCoeff_apply, map_pow]
            have hY0 : constantCoeff (G - 1) = 0 := by
              rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, hg0, sub_self]
            rw [hY0, zero_pow (by omega : j ≠ 0)]
          rw [h0, zero_mul]
          simp

private theorem pInt_coeff_of_pInt_coeff_pow {p d : ℕ} [Fact p.Prime] {G : PowerSeries ℚ}
    (hd : d ≠ 0) (hpd : ¬ p ∣ d) (hg0 : coeff 0 G = 1)
    (hpow : ∀ n, 0 ≤ padicValRat p (coeff n (G ^ d))) (n : ℕ) :
    0 ≤ padicValRat p (coeff n G) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      by_cases hn0 : n = 0
      · rw [hn0, hg0]
        simp
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        have hG : G = (G - 1) + 1 := (sub_add_cancel _ _).symm
        have hadd : ((G - 1) + 1) ^ (e + 1)
            = ∑ k ∈ Finset.range (e + 1 + 1),
              (G - 1) ^ k * (((e + 1).choose k : ℕ) : PowerSeries ℚ) := by
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro k _
          rw [one_pow, mul_one]
        have hpow_n := hpow n
        rw [hG, hadd, map_sum] at hpow_n
        simp only [Finset.sum_range_succ', zero_add] at hpow_n
        have hT0 : coeff n ((G - 1) ^ 0 * ((((e + 1).choose 0 : ℕ)) : PowerSeries ℚ)) = 0 := by
          rw [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, coeff_one,
            ite_eq_right hn0]
        have hT1 : coeff n ((G - 1) ^ 1 * ((((e + 1).choose 1 : ℕ)) : PowerSeries ℚ))
            = coeff n G * ((e + 1 : ℕ) : ℚ) := by
          rw [pow_one, Nat.choose_one_right, coeff_mul_natCast, map_sub, coeff_one,
            ite_eq_right hn0, sub_zero]
        have hR : 0 ≤ padicValRat p (∑ k ∈ Finset.range e,
            coeff n ((G - 1) ^ (k + 1 + 1) * (((e + 1).choose (k + 1 + 1) : ℕ) :
              PowerSeries ℚ))) := by
          apply pInt_sum
          intro k _
          rw [coeff_mul_natCast]
          apply pInt_mul _ (pInt_natCast _)
          exact pInt_coeff_sub_one_pow_of_lt n (fun m hm => ih m hm) hg0 _ (by omega) _
            le_rfl
        rw [hT0, hT1] at hpow_n
        rw [add_zero] at hpow_n
        have hsub := pInt_sub hpow_n hR
        rw [add_sub_cancel_left] at hsub
        have hd' : e + 1 ≠ 0 := by omega
        have hE : (((e + 1 : ℕ)) : ℚ) ≠ 0 := by exact_mod_cast hd'
        have hdiv := pInt_div_of_not_dvd hsub hd' hpd
        rw [mul_div_cancel_right₀ _ hE] at hdiv
        exact hdiv

private theorem pInt_coeff_prod_mul {p : ℕ} [Fact p.Prime] {f g : PowerSeries ℚ}
    (hf : ∀ m, 0 ≤ padicValRat p (coeff m f)) (hg : ∀ m, 0 ≤ padicValRat p (coeff m g))
    (n : ℕ) : 0 ≤ padicValRat p (coeff n (f * g)) := by
  rw [coeff_mul]
  apply pInt_sum
  intro q _
  exact pInt_mul (hf _) (hg _)

private theorem pInt_coeff_prod {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ d ∈ s, ∀ m, 0 ≤ padicValRat p (coeff m (f d))) :
    ∀ n, 0 ≤ padicValRat p (coeff n (∏ d ∈ s, f d)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro n
      simp only [Finset.prod_empty]
      rw [coeff_one]
      by_cases hn : n = 0
      · rw [ite_eq_left hn]
        simp
      · rw [ite_eq_right hn]
        simp
  | insert x t hxt ih =>
      intro n
      rw [Finset.prod_insert hxt]
      have ht : ∀ m, 0 ≤ padicValRat p (coeff m (∏ d ∈ t, f d)) :=
        fun m => ih (fun d hd => hf d (Finset.mem_insert_of_mem hd)) m
      exact pInt_coeff_prod_mul (hf _ (Finset.mem_insert_self x t)) ht n

/-- **The Artin–Hasse exponential has $p$-integral coefficients.** Let $p$ be a prime and let
$F(z) = \exp\big(\sum_{j \ge 0} z^{p^j} / p^j\big) \in \mathbb{Q}[[z]]$ be the Artin–Hasse
exponential. For every $n \ge 0$, the coefficient of $z^n$ in $F$, written in lowest terms, has a
denominator not divisible by $p$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Corollary 29 (`integers-2024-A46-cor-29`). -/
public theorem artinHasse_coeff_den_not_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ p ∣ (PowerSeries.coeff n (PowerSeries.subst
      (PowerSeries.mk fun m : ℕ => if p ^ Nat.log p m = m then (m : ℚ)⁻¹ else 0)
      (PowerSeries.exp ℚ) : PowerSeries ℚ)).den := by
  have htrunc := artinHasse_eq_prod_one_sub_pow p n
  have hcoeff : PowerSeries.coeff n (PowerSeries.subst
        (PowerSeries.mk fun m : ℕ => if p ^ Nat.log p m = m then (m : ℚ)⁻¹ else 0)
        (PowerSeries.exp ℚ) : PowerSeries ℚ)
      = PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n with ¬ p ∣ d,
        (PowerSeries.subst (PowerSeries.mk fun m : ℕ => if m ≠ 0 ∧ d ∣ m then
            (-(ArithmeticFunction.moebius d : ℚ) / d) * (-(d : ℚ) / m) else 0)
          (PowerSeries.exp ℚ) : PowerSeries ℚ)) := by
    have h := congrArg (fun q : Polynomial ℚ => q.coeff n) htrunc
    rw [coeff_trunc, coeff_trunc] at h
    have hlt : n < n + 1 := Nat.lt_succ_self n
    rw [ite_eq_left hlt, ite_eq_left hlt] at h
    exact h
  rw [hcoeff]
  apply den_not_dvd_of_pInt
  apply pInt_coeff_prod
  intro d hd m
  rw [Finset.mem_filter, Finset.mem_Icc] at hd
  obtain ⟨⟨hd1, -⟩, hpd⟩ := hd
  have hd0 : d ≠ 0 := by omega
  have hL0 : constantCoeff (PowerSeries.mk fun m : ℕ => if m ≠ 0 ∧ d ∣ m then
      (-(ArithmeticFunction.moebius d : ℚ) / d) * (-(d : ℚ) / m) else 0) = 0 := by
    simp [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  have hg0 : PowerSeries.coeff 0 (PowerSeries.subst
      (PowerSeries.mk fun m : ℕ => if m ≠ 0 ∧ d ∣ m then
        (-(ArithmeticFunction.moebius d : ℚ) / d) * (-(d : ℚ) / m) else 0)
      (PowerSeries.exp ℚ) : PowerSeries ℚ) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hL0, constantCoeff_exp, map_one]
  exact pInt_coeff_of_pInt_coeff_pow hd0 hpd hg0
    (pInt_coeff_pow_artinHasseFactor p d hd0) m

end MetaMathlibExt
