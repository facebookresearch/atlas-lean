/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLK
import Mathlib.Topology.Instances.ZMod
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection

/-!
# Divisibility by four of regular partition counts

This module proves divisibility by four of `(4, 9)`-regular partition counts at `16n + 13`.
The proof clears Euler-product denominators, reduces modulo four, and uses three- and
two-dissections to establish the required coefficient vanishing.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 14 (`jis-2025-25.6.1-thm-14`).
-/

open PowerSeries UpperHalfPlane
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

local notation "S" => (ZMod 4)⟦X⟧
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "𝔉" k:arg => red (qEulerProduct k)
local notation "G" => PowerSeries.mk (fun n => (regularPartitionCount 4 9 n : ZMod 4))

private lemma hasProd_euler_mod_four (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : S) - X ^ (k * (i + 1))) (𝔉 k) := by
  have hcont : Continuous (map (Int.castRingHom (ZMod 4))) :=
    continuous_pi fun d => (continuous_of_discreteTopology (f := fun z : ℤ =>
      (z : ZMod 4))).comp (continuous_apply d)
  have hprod : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1)))
      (qEulerProduct k) := by
    rw [qEulerProduct_eq_expand k hk]
    have hcontExpand : Continuous (expand k hk : ℤ⟦X⟧ → ℤ⟦X⟧) := by
      rw [continuous_iff_continuousAt]
      intro F
      rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
      intro n
      by_cases hd : k ∣ n
      · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
      · simp [coeff_expand, hd]
    simpa only [Function.comp_def, map_sub, map_one, map_pow, expand_X, ← pow_mul] using
      (WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk) hcontExpand
  simpa only [Function.comp_def, map_sub, map_one, map_pow, map_X] using
    hprod.map red hcont

private lemma hasProd_euler_multiples_mod_four (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => if k ∣ i + 1 then (1 : S) - X ^ (i + 1) else 1) (𝔉 k) := by
  let shift (i : ℕ) := k * (i + 1) - 1
  have hshift (i : ℕ) : shift i + 1 = k * (i + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.succ_pos i))
  have hinj : Function.Injective shift := by
    intro i j hij
    have h : shift i + 1 = shift j + 1 := congrArg (· + 1) hij
    rw [hshift, hshift, mul_right_inj' hk, Nat.add_right_cancel_iff] at h
    exact h
  refine (hinj.hasProd_iff ?_).mp ?_
  · intro i hi
    have hnd : ¬ k ∣ i + 1 := by
      rintro ⟨j, hj⟩
      refine hi ⟨j - 1, ?_⟩
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj
      rw [← Nat.add_right_cancel_iff (n := 1), hshift,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), hj]
    simp [hnd]
  · simpa [Function.comp_def, hshift] using hasProd_euler_mod_four k hk

private lemma generatingFunction_mod_four : G * 𝔉 1 * 𝔉 36 = 𝔉 4 * 𝔉 9 := by
  have hG := Nat.Partition.hasProd_powerSeriesMk_card_restricted (ZMod 4)
    (fun i => ¬ 4 ∣ i ∧ ¬ 9 ∣ i)
  change HasProd (fun i : ℕ => if ¬ 4 ∣ i + 1 ∧ ¬ 9 ∣ i + 1 then
    ∑' j : ℕ, X ^ ((i + 1) * j) else 1) G at hG
  refine ((hG.mul (hasProd_euler_mod_four 1 one_ne_zero)).mul
    (hasProd_euler_multiples_mod_four 36 (by decide))).unique
    (((hasProd_euler_multiples_mod_four 4 (by decide)).mul
      (hasProd_euler_multiples_mod_four 9 (by decide))).congr_fun ?_)
  intro i
  have hboth : 36 ∣ i + 1 ↔ 4 ∣ i + 1 ∧ 9 ∣ i + 1 := by
    have h : Nat.Coprime 4 9 := by decide
    exact ⟨fun hd => ⟨dvd_of_mul_right_dvd (show 4 * 9 ∣ i + 1 from hd),
      dvd_of_mul_left_dvd (show 4 * 9 ∣ i + 1 from hd)⟩,
      fun hd => h.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩
  by_cases h4 : 4 ∣ i + 1 <;> by_cases h9 : 9 ∣ i + 1 <;> simp [hboth, h4, h9]
  simpa only [pow_mul] using WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (f := (X : S) ^ (i + 1)) (by simp)

private lemma euler_isUnit (k : ℕ) (hk : 0 < k) : IsUnit (𝔉 k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, map_one]
  exact isUnit_one

open UpperHalfPlane Function in
private def Evaluates (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ => (F.coeff n : ℂ) * Periodic.qParam 1 τ ^ n)
    (f (Periodic.qParam 1 τ))

private lemma Evaluates.mul {F H : ℤ⟦X⟧} {f h : ℂ → ℂ}
    (hf : Evaluates F f) (hh : Evaluates H h) :
    Evaluates (F * H) (fun q => f q * h q) := by
  intro τ
  let ι := Int.castRingHom ℂ
  simpa [← map_mul, coeff_map, ι] using
    ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι H)
      (fun z => f (Function.Periodic.qParam 1 z))
      (fun z => h (Function.Periodic.qParam 1 z))
      (by simpa [coeff_map, ι, Evaluates] using hf)
      (by simpa [coeff_map, ι, Evaluates] using hh) τ

private lemma Evaluates.add {F H : ℤ⟦X⟧} {f h : ℂ → ℂ}
    (hf : Evaluates F f) (hh : Evaluates H h) :
    Evaluates (F + H) (fun q => f q + h q) := by
  intro τ
  simpa [add_mul] using (hf τ).add (hh τ)

private lemma evaluates_one : Evaluates 1 (fun _ => 1) := by
  intro τ
  simpa +contextual [coeff_one, apply_ite, ite_mul] using hasSum_ite_eq (0 : ℕ) (1 : ℂ)

private lemma Evaluates.pow {F : ℤ⟦X⟧} {f : ℂ → ℂ} (hf : Evaluates F f) (n : ℕ) :
    Evaluates (F ^ n) (fun q => f q ^ n) := by
  induction n with
  | zero => simpa using evaluates_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private lemma evaluates_X : Evaluates X id := by
  intro τ
  simpa +contextual [coeff_X, apply_ite, ite_mul] using
    hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 τ)

private lemma evaluates_euler (k : ℕ) (hk : k ≠ 0) :
    Evaluates (qEulerProduct k) (fun q => eulerFunction (q ^ k)) := by
  rw [qEulerProduct_eq_expand k hk]
  intro τ
  have lt1 : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hk1 : ‖Function.Periodic.qParam 1 τ ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) lt1 hk
  have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (inj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries hk1).congr_fun fun n => ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private lemma Evaluates.eq_of_eq {F H : ℤ⟦X⟧} {f h : ℂ → ℂ}
    (hf : Evaluates F f) (hh : Evaluates H h)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → f q = h q) : F = H := by
  have hzero : cuspFunction 1 (0 : UpperHalfPlane → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : UpperHalfPlane → ℂ)) 0 :=
    hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - H.coeff m
  have hh' := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ => by
    have he := heq _ (Function.Periodic.qParam_ne_zero _)
      (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hh τ))
  rw [hzero] at hh'
  have hz := hh'.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  ext n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
    (congrFun hz n)
  simpa [c, sub_eq_zero] using hc

private lemma psi_neg_dissection :
    qEulerProduct 1 * qEulerProduct 4 * qEulerProduct 6 ^ 2 * qEulerProduct 9 ^ 2 *
        qEulerProduct 18 * qEulerProduct 36 ^ 2 =
      qEulerProduct 2 * qEulerProduct 3 * qEulerProduct 12 * qEulerProduct 18 ^ 6 -
        X * qEulerProduct 2 * qEulerProduct 6 ^ 2 * qEulerProduct 9 ^ 3 *
          qEulerProduct 36 ^ 3 := by
  rw [eq_sub_iff_add_eq]
  have h1 := evaluates_euler 1 one_ne_zero
  simp only [pow_one] at h1
  have h2 := evaluates_euler 2 (by decide)
  have h3 := evaluates_euler 3 (by decide)
  have h4 := evaluates_euler 4 (by decide)
  have h6 := evaluates_euler 6 (by decide)
  have h9 := evaluates_euler 9 (by decide)
  have h12 := evaluates_euler 12 (by decide)
  have h18 := evaluates_euler 18 (by decide)
  have h36 := evaluates_euler 36 (by decide)
  apply ((((((h1.mul h4).mul (h6.pow 2)).mul (h9.pow 2)).mul h18).mul
    (h36.pow 2)).add (((((evaluates_X.mul h2).mul (h6.pow 2)).mul (h9.pow 3)).mul
      (h36.pow 3)))).eq_of_eq (((h2.mul h3).mul h12).mul (h18.pow 6))
  intro q _ hq
  have hnorm (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have hne (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) ≠ 0 := by
    rw [eulerFunction_eq_tprod (hnorm k hk)]
    simp_rw [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro n he
      have he' : (q ^ k) ^ (n + 1) = 1 := by linear_combination -he
      have hn := pow_lt_one₀ (norm_nonneg _) (hnorm k hk) (Nat.succ_ne_zero n)
      rwa [← norm_pow, he', norm_one, lt_self_iff_false] at hn
    · simpa [pow_succ, norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg _) (hnorm k hk)).mul_right ‖q ^ k‖
  have h := ramanujanPsi_neg_dissection q hq
  simp only [QPochhammer.qPochhammerInfRaw_eq_eulerFunction hq,
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm 2 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm 3 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm 4 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm 6 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm 9 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm 12 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm 18 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm 36 (by decide))] at h
  field_simp [hne 2 (by decide), hne 6 (by decide), hne 9 (by decide),
    hne 18 (by decide), hne 36 (by decide)] at h
  dsimp only [id_eq]
  linear_combination h

private noncomputable def eulerUnit (k : ℕ) : Sˣ :=
  if hk : 0 < k then (euler_isUnit k hk).unit else 1

private lemma coe_eulerUnit (k : ℕ) (hk : 0 < k) : (eulerUnit k : S) = 𝔉 k := by
  simp only [eulerUnit, dite_eq_left hk, IsUnit.unit_spec]

private lemma fourth_eulerUnit (k : ℕ) (hk : 0 < k) :
    eulerUnit k ^ 4 = eulerUnit (2 * k) ^ 2 := by
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, coe_eulerUnit k hk,
    coe_eulerUnit (2 * k) (by omega), mul_one] using
    map_qEulerProduct_pow_mul_four_zmod_four k 1 hk

private lemma twice_euler_square (k : ℕ) (hk : 0 < k) :
    2 * 𝔉 k ^ 2 = 2 * 𝔉 (2 * k) := by
  ext n
  have h := qEulerProduct_iterated_primePower_congruence 2 1 k 1 1 Nat.prime_two hk
    (by decide) (by decide) (by decide) n
  have hh := h.mul_left' (c := 2)
  have hh' : 2 * coeff n (qEulerProduct k ^ 2) ≡
      2 * coeff n (qEulerProduct (2 * k)) [ZMOD 4] := by
    simpa [mul_comm k 2] using hh
  have hz := (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hh'
  simpa only [← map_pow, coeff_ofNat_mul, coeff_map, Int.coe_castRingHom,
    Int.cast_mul, Int.cast_ofNat] using hz

private lemma generatingFunction_intermediate :
    G * (𝔉 6 ^ 2 * 𝔉 9 ^ 3 * 𝔉 36 ^ 3) =
      𝔉 3 * 𝔉 12 * 𝔉 18 ^ 6 - X * (𝔉 6 ^ 2 * 𝔉 9 ^ 3 * 𝔉 36 ^ 3) +
        2 * X * G * (𝔉 3 * 𝔉 6 * 𝔉 18 ^ 3 * 𝔉 36 ^ 3) := by
  have hp := congrArg red psi_neg_dissection
  have hphi := congrArg red qEulerProduct_sq_div_three_dissection
  simp only [map_mul, map_pow, map_sub, map_X, map_ofNat] at hp hphi
  apply (euler_isUnit 2 (by decide)).mul_left_cancel
  linear_combination -(𝔉 6 * 𝔉 36 ^ 3 * G) * hphi +
    (𝔉 1 * 𝔉 6 ^ 2 * 𝔉 9 * 𝔉 18 * 𝔉 36 ^ 2) * generatingFunction_mod_four + hp

private noncomputable def quotientK : Sˣ :=
  eulerUnit 3 * eulerUnit 12 * eulerUnit 18 ^ 6 /
    (eulerUnit 6 ^ 2 * eulerUnit 9 ^ 3 * eulerUnit 36 ^ 3)

private noncomputable def quotientL : Sˣ :=
  eulerUnit 3 * eulerUnit 6 * eulerUnit 18 ^ 3 * eulerUnit 36 ^ 3 /
    (eulerUnit 6 ^ 2 * eulerUnit 9 ^ 3 * eulerUnit 36 ^ 3)

private lemma generatingFunction_quotient :
    G = (quotientK : S) - X + 2 * X * G * (quotientL : S) := by
  let D := eulerUnit 6 ^ 2 * eulerUnit 9 ^ 3 * eulerUnit 36 ^ 3
  apply D.isUnit.mul_right_cancel
  have hk : (quotientK : S) * D = 𝔉 3 * 𝔉 12 * 𝔉 18 ^ 6 := by
    rw [← Units.val_mul]
    have h : quotientK * D = eulerUnit 3 * eulerUnit 12 * eulerUnit 18 ^ 6 := by
      dsimp only [quotientK, D]
      simp only [div_eq_mul_inv]
      group
    rw [h]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val,
      coe_eulerUnit 3 (by decide), coe_eulerUnit 12 (by decide),
      coe_eulerUnit 18 (by decide)]
  have hl : (quotientL : S) * D = 𝔉 3 * 𝔉 6 * 𝔉 18 ^ 3 * 𝔉 36 ^ 3 := by
    rw [← Units.val_mul]
    have h : quotientL * D =
        eulerUnit 3 * eulerUnit 6 * eulerUnit 18 ^ 3 * eulerUnit 36 ^ 3 := by
      dsimp only [quotientL, D]
      simp only [div_eq_mul_inv]
      group
    rw [h]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val,
      coe_eulerUnit 3 (by decide), coe_eulerUnit 6 (by decide),
      coe_eulerUnit 18 (by decide), coe_eulerUnit 36 (by decide)]
  have hd : (D : S) = 𝔉 6 ^ 2 * 𝔉 9 ^ 3 * 𝔉 36 ^ 3 := by
    simp only [D, Units.val_mul, Units.val_pow_eq_pow_val,
      coe_eulerUnit 6 (by decide), coe_eulerUnit 9 (by decide),
      coe_eulerUnit 36 (by decide)]
  rw [add_mul, sub_mul, hk, mul_assoc (2 * X * G), hl, hd]
  exact generatingFunction_intermediate

private lemma generatingFunction_closed :
    G = (quotientK : S) - X + 2 * X * (quotientL : S) * (quotientK : S) -
      2 * X ^ 2 * (quotientL : S) := by
  have h4 : (4 : S) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 4))
      (show (4 : ZMod 4) = 0 by decide)
  linear_combination generatingFunction_quotient +
    2 * X * (quotientL : S) * generatingFunction_quotient +
    X ^ 2 * G * (quotientL : S) ^ 2 * h4

private lemma quotientK_eq : quotientK =
    eulerUnit 3 * eulerUnit 12 * eulerUnit 9 / (eulerUnit 6 ^ 2 * eulerUnit 36) := by
  have h18 : eulerUnit 18 ^ 6 = eulerUnit 9 ^ 12 := by
    rw [show eulerUnit 18 ^ 6 = (eulerUnit 18 ^ 2) ^ 3 by group,
      ← fourth_eulerUnit 9 (by decide)]
    group
  have h36 : eulerUnit 36 ^ 2 = eulerUnit 9 ^ 8 := by
    rw [← fourth_eulerUnit 18 (by decide),
      show eulerUnit 18 ^ 4 = (eulerUnit 18 ^ 2) ^ 2 by group,
      ← fourth_eulerUnit 9 (by decide)]
    group
  calc
    quotientK = eulerUnit 3 * eulerUnit 12 * eulerUnit 9 ^ 12 /
        (eulerUnit 6 ^ 2 * eulerUnit 9 ^ 3 * eulerUnit 36 ^ 3) := by
      rw [quotientK, h18]
    _ = (eulerUnit 3 * eulerUnit 12 * eulerUnit 9 /
        (eulerUnit 6 ^ 2 * eulerUnit 36)) * (eulerUnit 9 ^ 8 / eulerUnit 36 ^ 2) := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel
    _ = _ := by rw [h36, div_self', mul_one]

private noncomputable def coreQuotient : Sˣ := eulerUnit 3 ^ 3 / eulerUnit 1

private noncomputable def quotientA : Sˣ :=
  eulerUnit 1 * eulerUnit 3 * eulerUnit 4 / (eulerUnit 2 ^ 2 * eulerUnit 12)

private lemma expand_eulerUnit (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    Units.map (expand k (by omega) (R := ZMod 4)) (eulerUnit a) = eulerUnit (k * a) := by
  apply Units.ext
  simp only [Units.coe_map, coe_eulerUnit a ha, coe_eulerUnit (k * a) (Nat.mul_pos hk ha)]
  change expand k (by omega) (red (qEulerProduct a)) = red (qEulerProduct (k * a))
  rw [← map_expand, expand_qEulerProduct k a (by omega) (by omega)]

private lemma quotientK_expand :
    (quotientK : S) = expand 3 (by decide) (quotientA : S) := by
  have h : Units.map (expand 3 (by decide) (R := ZMod 4)) quotientA = quotientK := by
    rw [quotientA, quotientK_eq]
    simp only [map_div, map_mul, map_pow, expand_eulerUnit 3 1 (by decide) (by decide),
      expand_eulerUnit 3 2 (by decide) (by decide),
      expand_eulerUnit 3 3 (by decide) (by decide),
      expand_eulerUnit 3 4 (by decide) (by decide),
      expand_eulerUnit 3 12 (by decide) (by decide)]
    norm_num
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel
  exact congrArg Units.val h.symm

private lemma twice_quotientL :
    2 * (quotientL : S) = 2 * expand 3 (by decide) (coreQuotient : S) := by
  let D := eulerUnit 3 * eulerUnit 6 * eulerUnit 9 ^ 3
  have hl : quotientL * D = eulerUnit 3 ^ 2 * eulerUnit 18 ^ 3 := by
    dsimp only [quotientL, D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hc : Units.map (expand 3 (by decide) (R := ZMod 4)) coreQuotient * D =
      eulerUnit 6 * eulerUnit 9 ^ 6 := by
    rw [coreQuotient]
    simp only [map_div, map_pow, expand_eulerUnit 3 3 (by decide) (by decide),
      expand_eulerUnit 3 1 (by decide) (by decide)]
    norm_num
    dsimp only [D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  apply D.isUnit.mul_right_cancel
  have hl' := congrArg Units.val hl
  have hc' := congrArg Units.val hc
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    coe_eulerUnit 3 (by decide), coe_eulerUnit 6 (by decide),
    coe_eulerUnit 9 (by decide), coe_eulerUnit 18 (by decide)] at hl' hc'
  simp only [mul_assoc]
  change 2 * ((quotientL : S) * D) =
    2 * ((expand 3 (by decide) (coreQuotient : S)) * D)
  change expand 3 (by decide) (coreQuotient : S) * (D : S) = 𝔉 6 * 𝔉 9 ^ 6 at hc'
  rw [hl', hc']
  have hfour : 𝔉 9 ^ 4 = 𝔉 18 ^ 2 := by
    simpa only [mul_one] using map_qEulerProduct_pow_mul_four_zmod_four 9 1 (by decide)
  rw [show 𝔉 9 ^ 6 = 𝔉 9 ^ 2 * 𝔉 18 ^ 2 by rw [← hfour]; ring]
  linear_combination 𝔉 18 ^ 3 * twice_euler_square 3 (by decide) -
    𝔉 6 * 𝔉 18 ^ 2 * twice_euler_square 9 (by decide)

private lemma twice_quotientL_mul_quotientK :
    2 * (quotientL : S) * (quotientK : S) = 2 := by
  rw [twice_quotientL]
  let D := eulerUnit 6 ^ 2 * eulerUnit 36
  have h : Units.map (expand 3 (by decide) (R := ZMod 4)) coreQuotient * quotientK * D =
      eulerUnit 12 * eulerUnit 18 ^ 2 := by
    rw [coreQuotient, quotientK_eq]
    simp only [map_div, map_pow, expand_eulerUnit 3 3 (by decide) (by decide),
      expand_eulerUnit 3 1 (by decide) (by decide)]
    norm_num
    have hpow := fourth_eulerUnit 9 (by decide)
    rw [← hpow]
    dsimp only [D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hh := congrArg Units.val h
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    coe_eulerUnit 12 (by decide), coe_eulerUnit 18 (by decide)] at hh
  apply D.isUnit.mul_right_cancel
  rw [mul_assoc (2 : S), mul_assoc (2 : S)]
  change 2 * ((expand 3 (by decide) (coreQuotient : S)) * (quotientK : S) * D) = 2 * D
  change expand 3 (by decide) (coreQuotient : S) * (quotientK : S) * (D : S) =
    𝔉 12 * 𝔉 18 ^ 2 at hh
  rw [hh]
  change 2 * (𝔉 12 * 𝔉 18 ^ 2) = 2 * (𝔉 6 ^ 2 * 𝔉 36)
  linear_combination -𝔉 18 ^ 2 * twice_euler_square 6 (by decide) +
    𝔉 6 ^ 2 * twice_euler_square 18 (by decide)

private lemma generatingFunction_three_dissection :
    G = X + expand 3 (by decide) (quotientA : S) -
      2 * X ^ 2 * expand 3 (by decide) (coreQuotient : S) := by
  rw [generatingFunction_closed, ← quotientK_expand]
  linear_combination X * twice_quotientL_mul_quotientK - X ^ 2 * twice_quotientL

private lemma four_eq_zero : (4 : S) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 4))
    (show (4 : ZMod 4) = 0 by decide)

private lemma twice_of_reduction_eq (F H : S)
    (h : map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) F =
      map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) H) : 2 * F = 2 * H := by
  ext n
  have hn := congrArg (coeff n) h
  simp only [coeff_map] at hn
  have key : ∀ a b : ZMod 4,
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a =
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b → 2 * a = 2 * b := by decide
  simpa only [coeff_ofNat_mul] using key _ _ hn

private lemma twice_square (F : S) : 2 * F ^ 2 = 2 * expand 2 two_ne_zero F := by
  apply twice_of_reduction_eq
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [map_pow, map_expand]
  simpa only [ZMod.card] using
    (FiniteField.PowerSeries.expand_card
      (map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) F)).symm

private lemma square_eq_of_twice_eq (F H : S) (h : 2 * F = 2 * H) : F ^ 2 = H ^ 2 := by
  have hex : ∀ n, ∃ a : ZMod 4, coeff n (F - H) = 2 * a := by
    intro n
    have hn := congrArg (coeff n) h
    simp only [coeff_ofNat_mul] at hn
    have hz : 2 * coeff n (F - H) = 0 := by
      rw [map_sub]
      linear_combination hn
    exact (show ∀ x : ZMod 4, 2 * x = 0 → ∃ a, x = 2 * a by decide) _ hz
  choose a ha using hex
  have hFH : F = H + 2 * mk a := by
    ext n
    have hn := ha n
    simpa only [map_sub, map_add, coeff_ofNat_mul, coeff_mk, sub_eq_iff_eq_add,
      add_comm] using hn
  rw [hFH]
  linear_combination (H * mk a + mk a ^ 2) * four_eq_zero

private lemma fourth_power_expand (F : S) : F ^ 4 = expand 2 two_ne_zero (F ^ 2) := by
  have h := square_eq_of_twice_eq (F ^ 2) (expand 2 two_ne_zero F) (twice_square F)
  simpa only [← pow_mul, Nat.reduceMul, map_pow] using h

private noncomputable def quotientB : Sˣ :=
  eulerUnit 1 * eulerUnit 3 * eulerUnit 6 / eulerUnit 2

private lemma twice_coreQuotient : 2 * (coreQuotient : S) = 2 * (quotientB : S) := by
  let D := eulerUnit 1 * eulerUnit 2
  have hc : coreQuotient * D = eulerUnit 3 ^ 3 * eulerUnit 2 := by
    dsimp only [coreQuotient, D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have hb : quotientB * D = eulerUnit 1 ^ 2 * eulerUnit 3 * eulerUnit 6 := by
    dsimp only [quotientB, D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  apply D.isUnit.mul_right_cancel
  rw [mul_assoc (2 : S), mul_assoc (2 : S), ← Units.val_mul, ← Units.val_mul, hc, hb]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_eulerUnit 1 (by decide),
    coe_eulerUnit 2 (by decide), coe_eulerUnit 3 (by decide), coe_eulerUnit 6 (by decide)]
  linear_combination 𝔉 3 * 𝔉 2 * twice_euler_square 3 (by decide) -
    𝔉 3 * 𝔉 6 * twice_euler_square 1 (by decide)

private lemma quotientB_dissection :
    (quotientB : S) = 𝔉 4 ^ 2 - X * expand 2 two_ne_zero ((coreQuotient : S) ^ 2) := by
  let D := eulerUnit 2 ^ 2 * eulerUnit 4 ^ 2 * eulerUnit 8 ^ 2 *
    eulerUnit 12 ^ 2 * eulerUnit 24 ^ 2
  have hb : quotientB * D = eulerUnit 1 * eulerUnit 3 * eulerUnit 2 * eulerUnit 4 ^ 2 *
      eulerUnit 6 * eulerUnit 8 ^ 2 * eulerUnit 12 ^ 2 * eulerUnit 24 ^ 2 := by
    dsimp only [quotientB, D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have h8 : eulerUnit 8 ^ 2 = eulerUnit 4 ^ 4 := (fourth_eulerUnit 4 (by decide)).symm
  have h24 : eulerUnit 24 ^ 2 = eulerUnit 12 ^ 4 := (fourth_eulerUnit 12 (by decide)).symm
  have he : eulerUnit 4 ^ 2 * D = eulerUnit 2 ^ 2 * eulerUnit 8 ^ 4 * eulerUnit 12 ^ 6 := by
    dsimp only [D]
    rw [show eulerUnit 8 ^ 4 = (eulerUnit 8 ^ 2) ^ 2 by group, h8, h24]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have h12 : eulerUnit 12 ^ 2 = eulerUnit 6 ^ 4 := (fourth_eulerUnit 6 (by decide)).symm
  have h24' : eulerUnit 24 ^ 2 = eulerUnit 6 ^ 8 := by
    rw [h24, show eulerUnit 12 ^ 4 = (eulerUnit 12 ^ 2) ^ 2 by group, h12]
    group
  have ho : Units.map (expand 2 two_ne_zero (R := ZMod 4)) (coreQuotient ^ 2) * D =
      eulerUnit 4 ^ 6 * eulerUnit 6 ^ 2 * eulerUnit 24 ^ 4 := by
    rw [coreQuotient]
    simp only [map_pow, map_div, expand_eulerUnit 2 3 (by decide) (by decide),
      expand_eulerUnit 2 1 (by decide) (by decide)]
    norm_num
    dsimp only [D]
    rw [show eulerUnit 24 ^ 4 = (eulerUnit 24 ^ 2) ^ 2 by group, h8, h12, h24']
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  apply D.isUnit.mul_right_cancel
  have hb' := congrArg Units.val hb
  have he' := congrArg Units.val he
  have ho' := congrArg Units.val ho
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    coe_eulerUnit 1 (by decide), coe_eulerUnit 2 (by decide), coe_eulerUnit 3 (by decide),
    coe_eulerUnit 4 (by decide), coe_eulerUnit 6 (by decide), coe_eulerUnit 8 (by decide),
    coe_eulerUnit 12 (by decide), coe_eulerUnit 24 (by decide)] at hb' he' ho'
  have h := congrArg red f1_mul_f3_two_dissection
  simp only [map_mul, map_pow, map_sub, map_X] at h
  change expand 2 two_ne_zero ((coreQuotient : S) ^ 2) * (D : S) =
    𝔉 4 ^ 6 * 𝔉 6 ^ 2 * 𝔉 24 ^ 4 at ho'
  rw [sub_mul, mul_assoc X, hb', he', ho']
  simpa only [mul_assoc] using h

private noncomputable def quotientEvenA : Sˣ :=
  eulerUnit 4 ^ 2 * eulerUnit 6 ^ 3 /
    (eulerUnit 1 * eulerUnit 2 * eulerUnit 3 * eulerUnit 12 ^ 2)

private lemma quotientA_dissection :
    (quotientA : S) = expand 2 two_ne_zero (quotientEvenA : S) -
      X * expand 2 two_ne_zero (quotientB : S) := by
  let D := eulerUnit 2 ^ 3 * eulerUnit 4 * eulerUnit 6 * eulerUnit 8 ^ 2 *
    eulerUnit 12 ^ 3 * eulerUnit 24 ^ 2
  have ha : quotientA * D = eulerUnit 1 * eulerUnit 3 * eulerUnit 2 * eulerUnit 4 ^ 2 *
      eulerUnit 6 * eulerUnit 8 ^ 2 * eulerUnit 12 ^ 2 * eulerUnit 24 ^ 2 := by
    dsimp only [quotientA, D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have he : Units.map (expand 2 two_ne_zero (R := ZMod 4)) quotientEvenA * D =
      eulerUnit 2 ^ 2 * eulerUnit 8 ^ 4 * eulerUnit 12 ^ 6 := by
    rw [quotientEvenA]
    simp only [map_mul, map_div, map_pow, expand_eulerUnit 2 1 (by decide) (by decide),
      expand_eulerUnit 2 2 (by decide) (by decide),
      expand_eulerUnit 2 3 (by decide) (by decide),
      expand_eulerUnit 2 4 (by decide) (by decide),
      expand_eulerUnit 2 6 (by decide) (by decide),
      expand_eulerUnit 2 12 (by decide) (by decide)]
    norm_num
    dsimp only [D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have h8 : eulerUnit 8 ^ 2 = eulerUnit 4 ^ 4 := (fourth_eulerUnit 4 (by decide)).symm
  have ho : Units.map (expand 2 two_ne_zero (R := ZMod 4)) quotientB * D =
      eulerUnit 4 ^ 6 * eulerUnit 6 ^ 2 * eulerUnit 24 ^ 4 := by
    rw [quotientB]
    simp only [map_mul, map_div, expand_eulerUnit 2 1 (by decide) (by decide),
      expand_eulerUnit 2 2 (by decide) (by decide),
      expand_eulerUnit 2 3 (by decide) (by decide),
      expand_eulerUnit 2 6 (by decide) (by decide)]
    norm_num
    dsimp only [D]
    rw [show eulerUnit 24 ^ 4 = (eulerUnit 24 ^ 2) ^ 2 by group,
      ← fourth_eulerUnit 12 (by decide), h8,
      show eulerUnit 2 ^ 3 = eulerUnit 2 ^ 4 / eulerUnit 2 by
        apply Additive.ofMul.injective
        simp only [ofMul_pow, ofMul_div]
        abel,
      fourth_eulerUnit 2 (by decide)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  apply D.isUnit.mul_right_cancel
  have ha' := congrArg Units.val ha
  have he' := congrArg Units.val he
  have ho' := congrArg Units.val ho
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    coe_eulerUnit 1 (by decide), coe_eulerUnit 2 (by decide), coe_eulerUnit 3 (by decide),
    coe_eulerUnit 4 (by decide), coe_eulerUnit 6 (by decide), coe_eulerUnit 8 (by decide),
    coe_eulerUnit 12 (by decide), coe_eulerUnit 24 (by decide)] at ha' he' ho'
  change expand 2 two_ne_zero (quotientEvenA : S) * (D : S) =
    𝔉 2 ^ 2 * 𝔉 8 ^ 4 * 𝔉 12 ^ 6 at he'
  change expand 2 two_ne_zero (quotientB : S) * (D : S) =
    𝔉 4 ^ 6 * 𝔉 6 ^ 2 * 𝔉 24 ^ 4 at ho'
  have h := congrArg red f1_mul_f3_two_dissection
  simp only [map_mul, map_pow, map_sub, map_X] at h
  rw [sub_mul, mul_assoc X, ha', he', ho']
  simpa only [mul_assoc] using h

private lemma euler_four_expand : 𝔉 4 = expand 4 (by decide) (𝔉 1) := by
  have h := congrArg Units.val (expand_eulerUnit 4 1 (by decide) (by decide))
  simp only [Units.coe_map, coe_eulerUnit 1 (by decide),
    coe_eulerUnit 4 (by decide)] at h
  change expand 4 (by decide) (𝔉 1) = 𝔉 4 at h
  exact h.symm

private lemma twice_expand_square (F : S) :
    2 * expand 2 two_ne_zero (F ^ 2) = 2 * expand 4 (by decide) F := by
  have h := congrArg (expand 2 two_ne_zero (R := ZMod 4)) (twice_square F)
  simpa only [map_mul, map_ofNat, ← expand_mul, Nat.reduceMul] using h

private lemma coreQuotient_twice_dissection :
    2 * (coreQuotient : S) = 2 * expand 4 (by decide) (𝔉 1 ^ 2) -
      2 * X * expand 4 (by decide) (coreQuotient : S) := by
  rw [twice_coreQuotient, quotientB_dissection]
  calc
    2 * (𝔉 4 ^ 2 - X * expand 2 two_ne_zero ((coreQuotient : S) ^ 2)) =
        2 * 𝔉 4 ^ 2 - X * (2 * expand 2 two_ne_zero ((coreQuotient : S) ^ 2)) := by ring
    _ = 2 * expand 4 (by decide) (𝔉 1 ^ 2) -
        2 * X * expand 4 (by decide) (coreQuotient : S) := by
      rw [euler_four_expand, ← map_pow, twice_expand_square]
      ring

private lemma coreQuotient_square_dissection :
    (coreQuotient : S) ^ 2 = expand 4 (by decide) (𝔉 1 ^ 4) -
      2 * X * expand 4 (by decide) (𝔉 1 ^ 2 * (coreQuotient : S)) +
      X ^ 2 * expand 4 (by decide) ((coreQuotient : S) ^ 2) := by
  have hsq := square_eq_of_twice_eq (coreQuotient : S) (quotientB : S) twice_coreQuotient
  conv_lhs => rw [hsq, quotientB_dissection]
  have hfour : expand 2 two_ne_zero ((coreQuotient : S) ^ 4) =
      expand 4 (by decide) ((coreQuotient : S) ^ 2) := by
    rw [fourth_power_expand, ← expand_mul]
  calc
    (𝔉 4 ^ 2 - X * expand 2 two_ne_zero ((coreQuotient : S) ^ 2)) ^ 2 =
        𝔉 4 ^ 4 - X * 𝔉 4 ^ 2 * (2 * expand 2 two_ne_zero ((coreQuotient : S) ^ 2)) +
          X ^ 2 * expand 2 two_ne_zero ((coreQuotient : S) ^ 4) := by simp only [map_pow]; ring
    _ = expand 4 (by decide) (𝔉 1 ^ 4) -
        2 * X * expand 4 (by decide) (𝔉 1 ^ 2 * (coreQuotient : S)) +
        X ^ 2 * expand 4 (by decide) ((coreQuotient : S) ^ 2) := by
      rw [twice_expand_square, hfour, euler_four_expand]
      simp only [map_mul, map_pow]
      ring

private lemma coeff_expand_shift_zero (k : ℕ) (hk : k ≠ 0) (F : S) (d m : ℕ)
    (hd : d ≤ m) (h : ¬ k ∣ m - d) :
    coeff m (X ^ d * expand k hk F) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_left hd, coeff_expand_of_not_dvd k hk F h]

private lemma twice_coreQuotient_coeff_four_mul_add_two (k : ℕ) :
    2 * coeff (4 * k + 2) (coreQuotient : S) = 0 := by
  have h := congrArg (coeff (4 * k + 2)) coreQuotient_twice_dissection
  simp only [map_sub, coeff_ofNat_mul] at h
  have h0 : coeff (4 * k + 2) (expand 4 (by decide) (𝔉 1 ^ 2)) = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by omega)
  have h1 : coeff (4 * k + 2) (X * expand 4 (by decide) (coreQuotient : S)) = 0 := by
    simpa only [pow_one] using coeff_expand_shift_zero 4 (by decide)
      (coreQuotient : S) 1 (4 * k + 2) (by omega) (by omega)
  simpa only [mul_assoc, coeff_ofNat_mul, h0, h1, mul_zero, sub_zero] using h

private lemma twice_coreQuotient_coeff_sixteen_mul_add_nine (k : ℕ) :
    2 * coeff (16 * k + 9) (coreQuotient : S) = 0 := by
  have h := congrArg (coeff (16 * k + 9)) coreQuotient_twice_dissection
  have h0 : coeff (16 * k + 9) (expand 4 (by decide) (𝔉 1 ^ 2)) = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by omega)
  have h1 : coeff (16 * k + 9) (X * expand 4 (by decide) (coreQuotient : S)) =
      coeff (4 * k + 2) (coreQuotient : S) := by
    rw [show 16 * k + 9 = 4 * (4 * k + 2) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_mul]
  simpa only [map_sub, mul_assoc, coeff_ofNat_mul, h0, h1, mul_zero,
    twice_coreQuotient_coeff_four_mul_add_two, sub_zero] using h

private lemma coreQuotient_square_coeff_four_mul_add_three (k : ℕ) :
    coeff (4 * k + 3) ((coreQuotient : S) ^ 2) = 0 := by
  rw [coreQuotient_square_dissection, map_add, map_sub, mul_assoc (2 : S), coeff_ofNat_mul]
  rw [coeff_expand_of_not_dvd 4 (by decide) _ (by omega)]
  have h1 : coeff (4 * k + 3) (X * expand 4 (by decide)
      (𝔉 1 ^ 2 * (coreQuotient : S))) = 0 := by
    simpa only [pow_one] using coeff_expand_shift_zero 4 (by decide)
      (𝔉 1 ^ 2 * (coreQuotient : S)) 1 (4 * k + 3) (by omega) (by omega)
  rw [h1, coeff_expand_shift_zero 4 (by decide) _ 2 (4 * k + 3) (by omega) (by omega)]
  ring

private lemma quotientA_coeff_sixteen_mul_add_fifteen (k : ℕ) :
    coeff (16 * k + 15) (quotientA : S) = 0 := by
  rw [quotientA_dissection, map_sub, coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]
  rw [show 16 * k + 15 = 2 * (8 * k + 7) + 1 by omega, coeff_succ_X_mul,
    coeff_expand_mul, quotientB_dissection, map_sub]
  rw [euler_four_expand, ← map_pow, coeff_expand_of_not_dvd 4 (by decide) _ (by omega)]
  rw [show 8 * k + 7 = 2 * (4 * k + 3) + 1 by omega, coeff_succ_X_mul,
    coeff_expand_mul, coreQuotient_square_coeff_four_mul_add_three]
  ring

private lemma generatingFunction_coeff_sixteen_mul_add_thirteen (n : ℕ) :
    coeff (16 * n + 13) G = 0 := by
  rw [generatingFunction_three_dissection, map_sub, map_add, mul_assoc (2 : S),
    coeff_ofNat_mul, coeff_X, ite_eq_right (by omega), zero_add, coeff_X_pow_mul',
    ite_eq_left (by omega), show 16 * n + 13 - 2 = 16 * n + 11 by omega]
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn with hn | hn | hn
  · rw [coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
    ring
  · rw [coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
      show 16 * n + 11 = 3 * (16 * (n / 3) + 9) by omega, coeff_expand_mul,
      twice_coreQuotient_coeff_sixteen_mul_add_nine]
    ring
  · rw [show 16 * n + 13 = 3 * (16 * (n / 3) + 15) by omega, coeff_expand_mul,
      quotientA_coeff_sixteen_mul_add_fifteen,
      coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
    ring

@[expose] public section

/-- **$b_{4,9}(16n + 13)$ is divisible by $4$.** Let $b_{4,9}(n)$ be the number of partitions of
$n$ with no part divisible by $4$ or by $9$. For every natural number $n$,
$b_{4,9}(16n + 13) \equiv 0 \pmod 4$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 14 (`jis-2025-25.6.1-thm-14`). -/
public theorem regularPartitionCount_four_nine_sixteen_mul_add_thirteen (n : ℕ) :
    regularPartitionCount 4 9 (16 * n + 13) ≡ 0 [MOD 4] := by
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp
    (by simpa only [coeff_mk] using generatingFunction_coeff_sixteen_mul_add_thirteen n))

end

end MetaMathlibExt
