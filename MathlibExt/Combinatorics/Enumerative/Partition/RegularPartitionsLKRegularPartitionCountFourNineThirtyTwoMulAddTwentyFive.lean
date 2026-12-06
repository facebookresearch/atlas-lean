/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLK
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.Nat.ModEq
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# Divisibility by four of `(4, 9)`-regular partition counts

This module proves that the number of `(4, 9)`-regular partitions of `32n + 25` is divisible
by four. The proof derives the restricted-partition Euler product, transfers the psi
three-dissection to formal series, and extracts even and odd coefficients over `ZMod 4`.
The final quotient is expanded by six, so its odd coefficients vanish.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 15 (`jis-2025-25.6.1-thm-15`).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

private lemma hasProd_euler_multiples (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => if k ∣ i + 1 then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (qEulerProduct k) := by
  let shift (i : ℕ) := k * (i + 1) - 1
  have hshift (i : ℕ) : shift i + 1 = k * (i + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.succ_pos i))
  have hinj : Function.Injective shift := by
    intro i j hij
    have h : shift i + 1 = shift j + 1 := congrArg (· + 1) hij
    rw [hshift, hshift, mul_right_inj' hk, Nat.add_right_cancel_iff] at h
    exact h
  have hcont : Continuous (expand k hk : ℤ⟦X⟧ → ℤ⟦X⟧) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : k ∣ n
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
    · simp [coeff_expand, hd]
  refine (hinj.hasProd_iff ?_).mp ?_
  · intro i hi
    have hnd : ¬ k ∣ i + 1 := by
      rintro ⟨j, hj⟩
      refine hi ⟨j - 1, ?_⟩
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj
      rw [← Nat.add_right_cancel_iff (n := 1), hshift,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), hj]
    simp [hnd]
  · have hprod := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk) hcont
    rw [← qEulerProduct_eq_expand k hk] at hprod
    simpa [Function.comp_def, hshift, map_sub, map_one, map_pow, expand_X, ← pow_mul]
      using hprod

private lemma generatingFunction_four_nine :
    (mk fun n => (regularPartitionCount 4 9 n : ℤ)) * qEulerProduct 1 * qEulerProduct 36 =
      qEulerProduct 4 * qEulerProduct 9 := by
  have hG := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ
    (fun i => ¬ 4 ∣ i ∧ ¬ 9 ∣ i)
  change HasProd (fun i : ℕ => if ¬ 4 ∣ i + 1 ∧ ¬ 9 ∣ i + 1 then
    ∑' j : ℕ, X ^ ((i + 1) * j) else 1)
    (mk fun n => (regularPartitionCount 4 9 n : ℤ)) at hG
  rw [qEulerProduct_one]
  refine ((hG.mul (WithPiTopology.hasProd_one_sub_X_pow ℤ)).mul
    (hasProd_euler_multiples 36 (by decide))).unique
    (((hasProd_euler_multiples 4 (by decide)).mul
      (hasProd_euler_multiples 9 (by decide))).congr_fun ?_)
  intro i
  have hboth : 36 ∣ i + 1 ↔ 4 ∣ i + 1 ∧ 9 ∣ i + 1 :=
    ⟨fun h => ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩,
      fun h => (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h4 : 4 ∣ i + 1 <;> by_cases h9 : 9 ∣ i + 1 <;> simp [hboth, h4, h9]
  simpa only [pow_mul] using WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (f := (X : ℤ⟦X⟧) ^ (i + 1)) (by simp)

open UpperHalfPlane Function

local notation "𝔣" => qEulerProduct
local notation "𝕢" => Periodic.qParam 1

private lemma psi_three :
    qEulerProduct 2 ^ 2 * qEulerProduct 3 * qEulerProduct 18 * qEulerProduct 9 =
      qEulerProduct 1 * qEulerProduct 6 * qEulerProduct 9 ^ 3 +
        X * qEulerProduct 1 * qEulerProduct 3 * qEulerProduct 18 ^ 3 := by
  let E (k : ℕ) : ℂ⟦X⟧ := map (Int.castRingHom ℂ) (𝔣 k)
  have hs (k : ℕ) (hk : k ≠ 0) (τ : ℍ) :
      HasSum (fun n : ℕ ↦ (E k).coeff n * 𝕢 τ ^ n) (eulerFunction (𝕢 τ ^ k)) := by
    have hq : ‖𝕢 τ ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (Periodic.norm_qParam_lt_one one_pos τ.im_pos) hk
    have hinj : Function.Injective (k * ·) := mul_right_injective₀ hk
    dsimp only [E]
    rw [qEulerProduct_eq_expand k hk]
    apply (hinj.hasSum_iff ?_).mp
    · refine (hasSum_eulerFunction_pentagonalSeries hq).congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, coeff_map, coeff_expand_mul, pow_mul]
      congr 1
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨m, rfl⟩ := hn
        simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
      · simp [coeff_pentagonalSeries_eq_zero _ hn]
    · intro n hn
      have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
      simp [coeff_expand_of_not_dvd _ _ _ hd]
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  have h6 := hs 6 (by decide)
  have h9 := hs 9 (by decide)
  have h18 := hs 18 (by decide)
  have hmul := ModularCurve.hasSum_qParam_mul 1 one_pos
  have h2sq := hmul _ _ _ _ h2 h2
  have h9cube := hmul _ _ _ _ (hmul _ _ _ _ h9 h9) h9
  have h18cube := hmul _ _ _ _ (hmul _ _ _ _ h18 h18) h18
  have hX (τ : ℍ) : HasSum (fun n : ℕ ↦ (X : ℂ⟦X⟧).coeff n * 𝕢 τ ^ n) (𝕢 τ) := by
    simpa +contextual [coeff_X, apply_ite, ite_mul] using hasSum_ite_eq (1 : ℕ) (𝕢 τ)
  have hl := hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ h2sq h3) h18) h9
  have hr1 := hmul _ _ _ _ (hmul _ _ _ _ h1 h6) h9cube
  have hr2 := hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ hX h1) h3) h18cube
  have heq (q : ℂ) (hq : ‖q‖ < 1) :
      eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 3) * eulerFunction (q ^ 18) *
          eulerFunction (q ^ 9) =
        eulerFunction q * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 3 +
          q * eulerFunction q * eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 3 := by
    have hn (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq hk
    have h := ramanujanPsi_three_dissection q hq
    simp only [QPochhammer.qPochhammerInfRaw_eq_eulerFunction hq,
      QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hn 2 (by decide)),
      QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hn 3 (by decide)),
      QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hn 6 (by decide)),
      QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hn 9 (by decide)),
      QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hn 18 (by decide))] at h
    have ne (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) ≠ 0 := by
      rw [eulerFunction_eq_tprod (hn k hk)]
      simp_rw [sub_eq_add_neg]
      apply tprod_one_add_ne_zero_of_summable
      · intro n he
        have he' : (q ^ k) ^ (n + 1) = 1 := by linear_combination -he
        have := pow_lt_one₀ (norm_nonneg (q ^ k)) (hn k hk) (Nat.succ_ne_zero n)
        rwa [← norm_pow, he', norm_one, lt_self_iff_false] at this
      · simpa [pow_succ, norm_mul, norm_pow] using
          (summable_geometric_of_lt_one (norm_nonneg (q ^ k)) (hn k hk)).mul_right ‖q ^ k‖
    have ne1 : eulerFunction q ≠ 0 := by simpa using ne 1 (by decide)
    field_simp [ne1, ne 3 (by decide), ne 9 (by decide), ne 18 (by decide)] at h
    linear_combination h
  let D := E 2 * E 2 * E 3 * E 18 * E 9 -
    (E 1 * E 6 * (E 9 * E 9 * E 9) + X * E 1 * E 3 * (E 18 * E 18 * E 18))
  have hD (τ : ℍ) : HasSum (fun n : ℕ ↦ D.coeff n • 𝕢 τ ^ n) (0 : ℂ) := by
    have h := (hl τ).sub ((hr1 τ).add (hr2 τ))
    have hz := heq (𝕢 τ) (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simp only [pow_two (eulerFunction (𝕢 τ ^ 2)),
      pow_succ (eulerFunction (𝕢 τ ^ 9)) 2, pow_two (eulerFunction (𝕢 τ ^ 9)),
      pow_succ (eulerFunction (𝕢 τ ^ 18)) 2, pow_two (eulerFunction (𝕢 τ ^ 18))] at hz
    simpa only [D, map_sub, map_add, sub_mul, add_mul, pow_one,
      smul_eq_mul, hz, sub_self] using h
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 :=
    hzero ▸ analyticAt_const
  apply PowerSeries.ext
  intro n
  have hc := UpperHalfPlane.qExpansion_coeff_unique (0 : C(ℍ, ℂ)) one_pos han hD n
  have hc0 : D.coeff n = 0 := by
    simpa [qExpansion, cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero] using hc
  have hmap : D = map (Int.castRingHom ℂ)
      (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 18 * 𝔣 9 -
        (𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3)) := by
    simp only [D, E, map_sub, map_add, map_mul, map_X, pow_succ, pow_zero, one_mul]
  rw [hmap, coeff_map] at hc0
  change (((𝔣 2 ^ 2 * 𝔣 3 * 𝔣 18 * 𝔣 9 -
    (𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3)).coeff n : ℤ) : ℂ) = 0 at hc0
  simpa only [map_sub, sub_eq_zero] using (Int.cast_eq_zero.mp hc0)

@[irreducible] private noncomputable def eulerUnit (k : ℕ) : (ZMod 4)⟦X⟧ˣ :=
  if hk : 1 ≤ k then
    (show IsUnit (map (Int.castRingHom (ZMod 4)) (qEulerProduct k)) from by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      change IsUnit ((constantCoeff (qEulerProduct k) : ℤ) : ZMod 4)
      rw [constantCoeff_qEulerProduct hk]
      exact isUnit_one).unit
  else 1

private lemma eulerUnit_val (k : ℕ) (hk : 1 ≤ k) :
    (eulerUnit k : (ZMod 4)⟦X⟧) = map (Int.castRingHom (ZMod 4)) (qEulerProduct k) := by
  simp [eulerUnit, hk, IsUnit.unit_spec]

private lemma eulerUnit_four (k : ℕ) (hk : 1 ≤ k) :
    eulerUnit k ^ 4 = eulerUnit (2 * k) ^ 2 := by
  apply Units.val_injective
  simp only [Units.val_pow_eq_pow_val, eulerUnit_val k hk,
    eulerUnit_val (2 * k) (by omega)]
  simpa using map_qEulerProduct_pow_mul_four_zmod_four k 1 (by omega)

private lemma expand_eulerUnit (a k : ℕ) (ha : a ≠ 0) (hk : 1 ≤ k) :
    Units.map (expand a ha).toMonoidHom (eulerUnit k) = eulerUnit (a * k) := by
  apply Units.val_injective
  change expand a ha (eulerUnit k : (ZMod 4)⟦X⟧) = _
  rw [eulerUnit_val k hk,
    eulerUnit_val (a * k) (Nat.mul_pos (Nat.pos_of_ne_zero ha) hk), ← map_expand,
    expand_qEulerProduct a k ha (by omega)]

private noncomputable def cut (r : ℕ) : (ZMod 4)⟦X⟧ →+ (ZMod 4)⟦X⟧ where
  toFun F := mk fun n => F.coeff (2 * n + r)
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

private lemma cut_expand_zero (F : (ZMod 4)⟦X⟧) : cut 0 (expand 2 (by decide) F) = F := by
  ext n
  simp [cut]

private lemma cut_expand_one (F : (ZMod 4)⟦X⟧) : cut 1 (expand 2 (by decide) F) = 0 := by
  ext n
  simp only [cut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_mk, map_zero]
  exact coeff_expand_of_not_dvd 2 (by decide) F (by omega)

private lemma cut_X_expand_zero (F : (ZMod 4)⟦X⟧) :
    cut 0 (X * expand 2 (by decide) F) = 0 := by
  ext n
  simp only [cut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_mk, map_zero]
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2 * (n + 1) + 0 = 2 * n + 1 + 1 by omega, coeff_succ_X_mul]
    exact coeff_expand_of_not_dvd 2 (by decide) F (by omega)

private lemma cut_X_expand_one (F : (ZMod 4)⟦X⟧) :
    cut 1 (X * expand 2 (by decide) F) = F := by
  ext n
  simp [cut, coeff_succ_X_mul]

private lemma split_series (F : (ZMod 4)⟦X⟧) :
    F = expand 2 (by decide) (cut 0 F) + X * expand 2 (by decide) (cut 1 F) := by
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [map_add, coeff_expand_mul]
    have hz : (X * expand 2 (by decide) (cut 1 F)).coeff (2 * m) = 0 := by
      have h := congrArg (coeff m) (cut_X_expand_zero (cut 1 F))
      simpa [cut] using h
    rw [hz]
    simp [cut]
  · have hm : n = 2 * (n / 2) + 1 := by omega
    rw [map_add, coeff_expand_of_not_dvd 2 (by decide) _ hn, zero_add, hm,
      coeff_succ_X_mul, coeff_expand_mul]
    simp [cut]

private lemma cut_mul_expand (r : ℕ) (hr : r ≤ 1) (F G : (ZMod 4)⟦X⟧) :
    cut r (F * expand 2 (by decide) G) = cut r F * G := by
  have h : F * expand 2 (by decide) G =
      expand 2 (by decide) (cut 0 F * G) + X * expand 2 (by decide) (cut 1 F * G) := by
    conv_lhs => rw [split_series F]
    rw [map_mul, map_mul]
    ring
  rw [h, map_add]
  interval_cases r
  · rw [cut_expand_zero, cut_X_expand_zero, add_zero]
  · rw [cut_expand_one, cut_X_expand_one, zero_add]

private lemma quotient_identity (A D B C : (ZMod 4)⟦X⟧ˣ) (c : (ZMod 4)⟦X⟧) (s : ℕ)
    (h : (↑(A * D) : (ZMod 4)⟦X⟧) = (B : (ZMod 4)⟦X⟧) +
      c * X ^ s * (C : (ZMod 4)⟦X⟧)) :
    (A : (ZMod 4)⟦X⟧) = (↑(B / D) : (ZMod 4)⟦X⟧) +
      c * X ^ s * (↑(C / D) : (ZMod 4)⟦X⟧) := by
  have he := congrArg (· * (↑D⁻¹ : (ZMod 4)⟦X⟧)) h
  simpa [div_eq_mul_inv, Units.val_mul, add_mul, mul_assoc] using he

private lemma generating_ratio :
    (mk fun n => (regularPartitionCount 4 9 n : ZMod 4)) =
      (↑(eulerUnit 4 * eulerUnit 9 / (eulerUnit 1 * eulerUnit 36)) : (ZMod 4)⟦X⟧) := by
  let D := eulerUnit 1 * eulerUnit 36
  let N := eulerUnit 4 * eulerUnit 9
  have h := congrArg (map (Int.castRingHom (ZMod 4))) generatingFunction_four_nine
  have hG : map (Int.castRingHom (ZMod 4)) (mk fun n => (regularPartitionCount 4 9 n : ℤ)) =
      mk fun n => (regularPartitionCount 4 9 n : ZMod 4) := by
    ext n
    simp
  rw [map_mul, map_mul, map_mul, hG] at h
  have he : (mk fun n => (regularPartitionCount 4 9 n : ZMod 4)) * ↑D = ↑N := by
    simpa only [D, N, Units.val_mul, eulerUnit_val 1 (by decide),
      eulerUnit_val 4 (by decide), eulerUnit_val 9 (by decide),
      eulerUnit_val 36 (by decide), mul_assoc] using h
  calc
    _ = ((mk fun n => (regularPartitionCount 4 9 n : ZMod 4)) * ↑D) * ↑D⁻¹ := by
      simp [mul_assoc]
    _ = _ := by rw [he]; rfl

local notation "P" => (ZMod 4)⟦X⟧
local notation "u" => eulerUnit

private lemma psi_dissection :
    (↑(u 2 ^ 2 / u 1) : P) = (↑(u 6 * u 9 ^ 2 / (u 3 * u 18)) : P) + (1 : P) * X ^ 1 * (↑(u 18 ^ 2
      / u 9) : P) := by
  have h0 := congrArg (map (Int.castRingHom (ZMod 4)))
    psi_three
  have h : (↑((u 2 ^ 2 / u 1) * (u 1 * u 3 * u 18 * u 9)) : P) = (↑(u 1 * u 6 * u 9 ^ 3) : P) +
      (1 : P) * X ^ 1 * (↑(u 1 * u 3 * u 18 ^ 3) : P) := by
    rw [show (u 2 ^ 2 / u 1) * (u 1 * u 3 * u 18 * u 9) = (u 2 ^ 2 * u 3 * u 18 * u 9) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel]
    simpa (disch := omega) only [Units.val_mul, Units.val_pow_eq_pow_val,
      eulerUnit_val, map_mul, map_pow, map_add, map_sub, map_ofNat, PowerSeries.map_X,
      sub_eq_add_neg, neg_mul, neg_one_mul, one_mul, pow_one, mul_assoc] using h0
  have hq := quotient_identity (u 2 ^ 2 / u 1) (u 1 * u 3 * u 18 * u 9) (u 1 * u 6 * u 9 ^ 3) (u 1
    * u 3 * u 18 ^ 3) (1) 1 h
  rw [show (u 1 * u 6 * u 9 ^ 3) / (u 1 * u 3 * u 18 * u 9) = (u 6 * u 9 ^ 2 / (u 3 * u 18)) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel,
    show (u 1 * u 3 * u 18 ^ 3) / (u 1 * u 3 * u 18 * u 9) = (u 18 ^ 2 / u 9) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel] at hq
  exact hq

private lemma reciprocal_pair (a : ℕ) (ha : a ≠ 0) :
    (↑((1 : Pˣ) / (u a * u (3 * a))) : P) = (↑(u (8*a)^2 * u (12*a)^5 / (u (2*a)^2 * u (4*a) * u
      (6*a)^4 * u (24*a)^2)) : P) + (1 : P) * X ^ a * (↑(u (4*a)^5 * u (24*a)^2 / (u (2*a)^4 * u
      (6*a)^2 * u (8*a)^2 * u (12*a))) : P) := by
  have h0 := congrArg (map (Int.castRingHom (ZMod 4)))
    (congrArg (expand a ha) one_div_f1_f3_two_dissection)
  simp only [map_mul, map_pow, map_add, expand_X,
    expand_qEulerProduct a 1 ha (by decide),
    expand_qEulerProduct a 2 ha (by decide),
    expand_qEulerProduct a 3 ha (by decide),
    expand_qEulerProduct a 4 ha (by decide),
    expand_qEulerProduct a 6 ha (by decide),
    expand_qEulerProduct a 8 ha (by decide),
    expand_qEulerProduct a 12 ha (by decide),
    expand_qEulerProduct a 24 ha (by decide), Nat.mul_one] at h0
  have h : (↑(((1 : Pˣ) / (u a * u (3 * a))) * (u a * u (3*a) * u (2*a)^4 * u (4*a) * u (6*a)^4 *
    u (8*a)^2 * u (12*a) * u (24*a)^2)) : P) = (↑(u a * u (3*a) * u (2*a)^2 * u (8*a)^4 * u
    (12*a)^6) : P) +
      (1 : P) * X ^ a * (↑(u a * u (3*a) * u (4*a)^6 * u (6*a)^2 * u (24*a)^4) : P) := by
    rw [show ((1 : Pˣ) / (u a * u (3 * a))) * (u a * u (3*a) * u (2*a)^4 * u (4*a) * u (6*a)^4 * u
      (8*a)^2 * u (12*a) * u (24*a)^2) = (u (2*a)^4 * u (4*a) * u (6*a)^4 * u (8*a)^2 * u (12*a) *
      u (24*a)^2) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow,
        ofMul_one]
      abel]
    simpa (disch := omega) only [Units.val_mul, Units.val_pow_eq_pow_val,
      eulerUnit_val, map_mul, map_pow, map_add, map_sub, map_ofNat, PowerSeries.map_X,
      sub_eq_add_neg, neg_mul, neg_one_mul, one_mul, pow_one, mul_assoc,
      Nat.mul_comm a] using h0
  have hq := quotient_identity ((1 : Pˣ) / (u a * u (3 * a))) (u a * u (3*a) * u (2*a)^4 * u (4*a)
    * u (6*a)^4 * u (8*a)^2 * u (12*a) * u (24*a)^2) (u a * u (3*a) * u (2*a)^2 * u (8*a)^4 * u
    (12*a)^6) (u a * u (3*a) * u (4*a)^6 * u (6*a)^2 * u (24*a)^4) (1) a h
  rw [show (u a * u (3*a) * u (2*a)^2 * u (8*a)^4 * u (12*a)^6) / (u a * u (3*a) * u (2*a)^4 * u
    (4*a) * u (6*a)^4 * u (8*a)^2 * u (12*a) * u (24*a)^2) = (u (8*a)^2 * u (12*a)^5 / (u (2*a)^2
    * u (4*a) * u (6*a)^4 * u (24*a)^2)) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel,
    show (u a * u (3*a) * u (4*a)^6 * u (6*a)^2 * u (24*a)^4) / (u a * u (3*a) * u (2*a)^4 * u
      (4*a) * u (6*a)^4 * u (8*a)^2 * u (12*a) * u (24*a)^2) = (u (4*a)^5 * u (24*a)^2 / (u
      (2*a)^4 * u (6*a)^2 * u (8*a)^2 * u (12*a))) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel] at hq
  exact hq

private lemma product_pair :
    (↑(u 1 * u 3) : P) = (↑(u 2 * u 8 ^ 2 * u 12 ^ 4 / (u 4 ^ 2 * u 6 * u 24 ^ 2)) : P) + (-1 : P)
      * X ^ 1 * (↑(u 4 ^ 4 * u 6 * u 24 ^ 2 / (u 2 * u 8 ^ 2 * u 12 ^ 2)) : P) := by
  have h0 := congrArg (map (Int.castRingHom (ZMod 4)))
    f1_mul_f3_two_dissection
  have h : (↑((u 1 * u 3) * (u 2 * u 4 ^ 2 * u 6 * u 8 ^ 2 * u 12 ^ 2 * u 24 ^ 2)) : P) = (↑(u 2 ^
    2 * u 8 ^ 4 * u 12 ^ 6) : P) +
      (-1 : P) * X ^ 1 * (↑(u 4 ^ 6 * u 6 ^ 2 * u 24 ^ 4) : P) := by
    rw [show (u 1 * u 3) * (u 2 * u 4 ^ 2 * u 6 * u 8 ^ 2 * u 12 ^ 2 * u 24 ^ 2) = (u 1 * u 2 * u
      3 * u 4 ^ 2 * u 6 * u 8 ^ 2 * u 12 ^ 2 * u 24 ^ 2) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_pow]
      abel]
    simpa (disch := omega) only [Units.val_mul, Units.val_pow_eq_pow_val,
      eulerUnit_val, map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, PowerSeries.map_X,
      sub_eq_add_neg, neg_mul, neg_one_mul, one_mul, pow_one, mul_assoc, mul_comm, mul_left_comm]
        using h0
  have hq := quotient_identity (u 1 * u 3) (u 2 * u 4 ^ 2 * u 6 * u 8 ^ 2 * u 12 ^ 2 * u 24 ^ 2)
    (u 2 ^ 2 * u 8 ^ 4 * u 12 ^ 6) (u 4 ^ 6 * u 6 ^ 2 * u 24 ^ 4) (-1) 1 h
  rw [show (u 2 ^ 2 * u 8 ^ 4 * u 12 ^ 6) / (u 2 * u 4 ^ 2 * u 6 * u 8 ^ 2 * u 12 ^ 2 * u 24 ^ 2)
    = (u 2 * u 8 ^ 2 * u 12 ^ 4 / (u 4 ^ 2 * u 6 * u 24 ^ 2)) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel,
    show (u 4 ^ 6 * u 6 ^ 2 * u 24 ^ 4) / (u 2 * u 4 ^ 2 * u 6 * u 8 ^ 2 * u 12 ^ 2 * u 24 ^ 2) =
      (u 4 ^ 4 * u 6 * u 24 ^ 2 / (u 2 * u 8 ^ 2 * u 12 ^ 2)) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel] at hq
  exact hq

private lemma reciprocal_square (a : ℕ) (ha : a ≠ 0) :
    (↑((1 : Pˣ) / u a ^ 2) : P) = (↑(u (8*a)^5 / (u (2*a)^5 * u (16*a)^2)) : P) + (2 : P) * X ^ a
      * (↑(u (4*a)^2 * u (16*a)^2 / (u (2*a)^5 * u (8*a))) : P) := by
  have h0 := congrArg (map (Int.castRingHom (ZMod 4)))
    (congrArg (expand a ha) one_div_f1_sq_two_dissection)
  simp only [map_mul, map_pow, map_add, expand_X,
    expand_qEulerProduct a 1 ha (by decide),
    expand_qEulerProduct a 2 ha (by decide),
    expand_qEulerProduct a 4 ha (by decide),
    expand_qEulerProduct a 8 ha (by decide),
    expand_qEulerProduct a 16 ha (by decide), Nat.mul_one] at h0
  have h : (↑(((1 : Pˣ) / u a ^ 2) * (u a ^ 2 * u (2*a)^5 * u (8*a) * u (16*a)^2)) : P) = (↑(u a ^
    2 * u (8*a)^6) : P) +
      (2 : P) * X ^ a * (↑(u a ^ 2 * u (4*a)^2 * u (16*a)^4) : P) := by
    rw [show ((1 : Pˣ) / u a ^ 2) * (u a ^ 2 * u (2*a)^5 * u (8*a) * u (16*a)^2) = (u (2*a)^5 * u
      (8*a) * u (16*a)^2) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow,
        ofMul_one]
      abel]
    simpa (disch := omega) only [Units.val_mul, Units.val_pow_eq_pow_val,
      eulerUnit_val, map_mul, map_pow, map_add, map_sub, map_ofNat, PowerSeries.map_X,
      sub_eq_add_neg, neg_mul, neg_one_mul, one_mul, pow_one, mul_assoc,
      Nat.mul_comm a] using h0
  have hq := quotient_identity ((1 : Pˣ) / u a ^ 2) (u a ^ 2 * u (2*a)^5 * u (8*a) * u (16*a)^2)
    (u a ^ 2 * u (8*a)^6) (u a ^ 2 * u (4*a)^2 * u (16*a)^4) (2) a h
  rw [show (u a ^ 2 * u (8*a)^6) / (u a ^ 2 * u (2*a)^5 * u (8*a) * u (16*a)^2) = (u (8*a)^5 / (u
    (2*a)^5 * u (16*a)^2)) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel,
    show (u a ^ 2 * u (4*a)^2 * u (16*a)^4) / (u a ^ 2 * u (2*a)^5 * u (8*a) * u (16*a)^2) = (u
      (4*a)^2 * u (16*a)^2 / (u (2*a)^5 * u (8*a))) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel] at hq
  exact hq

private lemma cut_two (r : ℕ) (F : P) : cut r (2 * F) = 2 * cut r F := by
  rw [two_mul, map_add, two_mul]

local notation "ψ" => (↑(u 2 ^ 2 / u 1) : P)

private lemma odd_psi_nine :
    cut 1 (ψ * (u 9 : P)) = ψ * (↑(u 3 * u 18 / u 6) : P) := by
  have hpsi := congrArg (· * (u 9 : P)) psi_dissection
  simp only [one_mul, pow_one, add_mul, mul_assoc, ← Units.val_mul] at hpsi
  rw [show u 6 * u 9 ^ 2 / (u 3 * u 18) * u 9 = u 6 * u 9 ^ 3 / (u 3 * u 18) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel,
    show u 18 ^ 2 / u 9 * u 9 = u 18 ^ 2 by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel] at hpsi
  have hred : u 6 * u 9 ^ 3 / (u 3 * u 18) =
      u 6 * u 18 / (u 3 * u 9) := by
    calc
      _ = u 6 * u 9 ^ 4 / (u 3 * u 18 * u 9) := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow]
        abel
      _ = _ := by
        rw [eulerUnit_four 9 (by decide)]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow]
        abel
  rw [hred, show u 6 * u 18 / (u 3 * u 9) =
    u 6 * u 18 * ((1 : Pˣ) / (u 3 * u 9)) by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_one]
    abel, Units.val_mul, Units.val_mul, reciprocal_pair 3 (by decide)] at hpsi
  let A := u 24 ^ 2 * u 36 ^ 5 / (u 6 ^ 2 * u 12 * u 18 ^ 4 * u 72 ^ 2)
  let B := u 12 ^ 5 * u 72 ^ 2 / (u 6 ^ 4 * u 18 ^ 2 * u 24 ^ 2 * u 36)
  let M := u 3 * u 9 * (u 12 ^ 2 * u 18 ^ 5 /
    (u 3 ^ 2 * u 6 * u 9 ^ 4 * u 36 ^ 2))
  let N := u 6 ^ 5 * u 36 ^ 2 / (u 3 ^ 3 * u 9 * u 12 ^ 2 * u 18)
  have hA : (↑(u 6 * u 18 * A) : P) = expand 2 (by decide) (M : P) := by
    change (↑(u 6 * u 18 * A) : P) =
      (↑(Units.map (expand 2 (by decide)).toMonoidHom (M)) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [M, A, map_mul, map_div, map_pow, expand_eulerUnit]
  have hB : (↑(u 6 * u 18 * B) : P) = expand 2 (by decide) (N : P) := by
    change (↑(u 6 * u 18 * B) : P) =
      (↑(Units.map (expand 2 (by decide)).toMonoidHom (N)) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [N, B, map_mul, map_div, map_pow, expand_eulerUnit]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  have h18 : (↑(u 18 ^ 2) : P) = expand 2 (by decide) (↑(u 9 ^ 2) : P) := by
    change (↑(u 18 ^ 2) : P) =
      (↑(Units.map (expand 2 (by decide)).toMonoidHom (u 9 ^ 2)) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp only [map_pow, expand_eulerUnit 2 9 (by decide) (by decide)]
  have he : ψ * (u 9 : P) = expand 2 (by decide) (M : P) +
      X * expand 2 (by decide) (X * (N : P)) +
      X * expand 2 (by decide) (↑(u 9 ^ 2) : P) := by
    calc
      _ = (↑(u 6 * u 18 * A) : P) + X ^ 3 * (↑(u 6 * u 18 * B) : P) +
          X * (↑(u 18 ^ 2) : P) := by
        rw [hpsi]
        simp only [A, B, Units.val_mul, one_mul]
        ring
      _ = _ := by rw [hA, hB, h18, map_mul, expand_X]; ring
  rw [he, map_add, map_add, cut_expand_one, cut_X_expand_one, cut_X_expand_one, zero_add]
  have hN : N = u 3 * u 18 ^ 3 / (u 6 * u 9) := by
    dsimp only [N]
    calc
      _ = (u 3 * u 18 ^ 3 / (u 6 * u 9)) *
        ((u 6 ^ 2 * u 6 ^ 4) * u 36 ^ 2 / (u 3 ^ 4 * u 12 ^ 2 * u 18 ^ 4)) := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow]
        abel
      _ = _ := by
        rw [eulerUnit_four 3 (by decide), eulerUnit_four 6 (by decide),
          eulerUnit_four 18 (by decide)]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow]
        abel
  rw [hN]
  have hr := congrArg (· * (↑(u 3 * u 18 / u 6) : P)) psi_dissection
  simp only [one_mul, pow_one, add_mul, mul_assoc, ← Units.val_mul] at hr
  rw [show u 6 * u 9 ^ 2 / (u 3 * u 18) * (u 3 * u 18 / u 6) = u 9 ^ 2 by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel,
    show u 18 ^ 2 / u 9 * (u 3 * u 18 / u 6) = u 3 * u 18 ^ 3 / (u 6 * u 9) by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel] at hr
  simpa only [Units.val_mul, add_comm] using hr.symm

local notation "G" => mk fun n => (regularPartitionCount 4 9 n : ZMod 4)
local notation "H" => (↑(u 1 * u 2 * u 3 / u 6) : P)
local notation "J" => (↑(u 1 ^ 2 * u 2 ^ 2 / u 3 ^ 2) : P)
local notation "K" => (↑(u 4 * u 12 / (u 1 * u 3 ^ 5)) : P)

private lemma odd_generating : cut 1 G = H := by
  let D := u 4 / (u 2 ^ 2 * u 36)
  let d := u 2 / (u 1 ^ 2 * u 18)
  have hD : (D : P) = expand 2 (by decide) (d : P) := by
    change (D : P) = (↑(Units.map (expand 2 (by decide)).toMonoidHom d) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [D, d, map_mul, map_div, map_pow, expand_eulerUnit]
  rw [generating_ratio, show u 4 * u 9 / (u 1 * u 36) =
    (u 2 ^ 2 / u 1) * u 9 * D by
    dsimp only [D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel, Units.val_mul, Units.val_mul, hD, cut_mul_expand 1 (by decide), odd_psi_nine]
  rw [← Units.val_mul, ← Units.val_mul]
  apply congrArg (fun v : Pˣ => (v : P))
  calc
    _ = (u 1 * u 2 * u 3 / u 6) * (u 2 ^ 2 / u 1 ^ 4) := by
      dsimp only [d]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel
    _ = _ := by rw [eulerUnit_four 1 (by decide)]; simp

private lemma even_H : cut 0 H = J := by
  let D := u 2 / u 6
  let A := u 2 ^ 2 * u 8 ^ 2 * u 12 ^ 4 / (u 4 ^ 2 * u 6 ^ 2 * u 24 ^ 2)
  let B := u 4 ^ 4 * u 24 ^ 2 / (u 8 ^ 2 * u 12 ^ 2)
  let a := u 1 ^ 2 * u 4 ^ 2 * u 6 ^ 4 / (u 2 ^ 2 * u 3 ^ 2 * u 12 ^ 2)
  let b := u 2 ^ 4 * u 12 ^ 2 / (u 4 ^ 2 * u 6 ^ 2)
  have hp := congrArg (· * (D : P)) product_pair
  simp only [pow_one, add_mul, mul_assoc, ← Units.val_mul] at hp
  simp only [← mul_assoc] at hp
  rw [show u 1 * u 3 * D = u 1 * u 2 * u 3 / u 6 by
    dsimp only [D]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel,
    show (u 2 * u 8 ^ 2 * u 12 ^ 4 / (u 4 ^ 2 * u 6 * u 24 ^ 2)) * D = A by
      dsimp only [D, A]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel,
    show (u 4 ^ 4 * u 6 * u 24 ^ 2 / (u 2 * u 8 ^ 2 * u 12 ^ 2)) * D = B by
      dsimp only [D, B]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel] at hp
  have hA : (A : P) = expand 2 (by decide) (a : P) := by
    change (A : P) = (↑(Units.map (expand 2 (by decide)).toMonoidHom a) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [A, a, map_mul, map_div, map_pow, expand_eulerUnit]
  have hB : (B : P) = expand 2 (by decide) (b : P) := by
    change (B : P) = (↑(Units.map (expand 2 (by decide)).toMonoidHom b) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [B, b, map_mul, map_div, map_pow, expand_eulerUnit]
  rw [hp, hA, hB, neg_one_mul, neg_mul, map_add, map_neg,
    cut_expand_zero, cut_X_expand_zero, neg_zero, add_zero]
  apply congrArg (fun v : Pˣ => (v : P))
  calc
    a = (u 1 ^ 2 * u 2 ^ 2 / u 3 ^ 2) *
      (u 4 ^ 2 * u 6 ^ 4 / (u 2 ^ 4 * u 12 ^ 2)) := by
      dsimp only [a]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel
    _ = _ := by rw [eulerUnit_four 2 (by decide), eulerUnit_four 6 (by decide)]; simp

private lemma even_product (A B C D : P) :
    cut 0 ((expand 2 (by decide) A + 2 * (X * expand 2 (by decide) B)) *
      (expand 2 (by decide) C + 2 * (X * expand 2 (by decide) D))) = A * C := by
  have h4 : (4 : P) = 0 := by
    change PowerSeries.C (4 : ZMod 4) = 0
    rw [show (4 : ZMod 4) = 0 by decide, map_zero]
  have he : (expand 2 (by decide) A + 2 * (X * expand 2 (by decide) B)) *
      (expand 2 (by decide) C + 2 * (X * expand 2 (by decide) D)) =
      expand 2 (by decide) (A * C) + 2 * (X * expand 2 (by decide) (A * D + B * C)) := by
    calc
      _ = expand 2 (by decide) (A * C) +
          2 * (X * expand 2 (by decide) (A * D + B * C)) +
          4 * X ^ 2 * expand 2 (by decide) (B * D) := by
        simp only [map_mul, map_add]
        ring
      _ = _ := by rw [h4]; simp
  rw [he, map_add, cut_expand_zero, cut_two, cut_X_expand_zero, mul_zero, add_zero]

private lemma square_dissection :
    (↑(u 1 ^ 2) : P) = expand 2 (by decide) (↑(u 4 / u 1 ^ 3) : P) +
      2 * (X * expand 2 (by decide) (↑(u 2 ^ 2 * u 8 ^ 2 / (u 1 ^ 3 * u 4)) : P)) := by
  let A := u 4 / u 1 ^ 3
  let B := u 2 ^ 2 * u 8 ^ 2 / (u 1 ^ 3 * u 4)
  have h1 := congrArg (· * (↑(u 2 ^ 2) : P)) (reciprocal_square 1 (by decide))
  simp only [pow_one, add_mul, mul_assoc, ← Units.val_mul] at h1
  have hf : (1 : Pˣ) / u 1 ^ 2 * u 2 ^ 2 = u 1 ^ 2 := by
    rw [← eulerUnit_four 1 (by decide)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one]
    abel
  have hA : u 8 ^ 5 / (u 2 ^ 5 * u 16 ^ 2) * u 2 ^ 2 = u 8 / u 2 ^ 3 := by
    calc
      _ = u 8 * u 8 ^ 4 / (u 2 ^ 3 * u 16 ^ 2) := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow]
        abel
      _ = _ := by
        rw [eulerUnit_four 8 (by decide)]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow]
        abel
  have hB : (u 4 ^ 2 * u 16 ^ 2 / (u 2 ^ 5 * u 8)) * u 2 ^ 2 =
      u 4 ^ 2 * u 16 ^ 2 / (u 2 ^ 3 * u 8) := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow]
    abel
  rw [hf, hA, hB] at h1
  have hAe : (↑(u 8 / u 2 ^ 3) : P) = expand 2 (by decide) (A : P) := by
    change _ = (↑(Units.map (expand 2 (by decide)).toMonoidHom A) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [A, map_div, map_pow, expand_eulerUnit]
  have hBe : (↑(u 4 ^ 2 * u 16 ^ 2 / (u 2 ^ 3 * u 8)) : P) =
      expand 2 (by decide) (B : P) := by
    change _ = (↑(Units.map (expand 2 (by decide)).toMonoidHom B) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [B, map_mul, map_div, map_pow, expand_eulerUnit]
  rw [hAe, hBe] at h1
  simpa only [mul_assoc] using h1

private lemma inverse_three_dissection :
    (↑((1 : Pˣ) / u 3 ^ 2) : P) = expand 2 (by decide) (↑(u 12 / u 3 ^ 5) : P) +
      2 * (X * expand 2 (by decide) (X *
        (↑(u 6 ^ 2 * u 24 ^ 2 / (u 3 ^ 5 * u 12)) : P))) := by
  let C := u 12 / u 3 ^ 5
  let D := u 6 ^ 2 * u 24 ^ 2 / (u 3 ^ 5 * u 12)
  have h3 := reciprocal_square 3 (by decide)
  have hC : u 24 ^ 5 / (u 6 ^ 5 * u 48 ^ 2) = u 24 / u 6 ^ 5 := by
    calc
      _ = u 24 * u 24 ^ 4 / (u 6 ^ 5 * u 48 ^ 2) := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow]
        abel
      _ = _ := by
        rw [eulerUnit_four 24 (by decide)]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow]
        abel
  rw [hC] at h3
  have hCe : (↑(u 24 / u 6 ^ 5) : P) = expand 2 (by decide) (C : P) := by
    change _ = (↑(Units.map (expand 2 (by decide)).toMonoidHom C) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [C, map_div, map_pow, expand_eulerUnit]
  have hDe : (↑(u 12 ^ 2 * u 48 ^ 2 / (u 6 ^ 5 * u 24)) : P) =
      expand 2 (by decide) (D : P) := by
    change _ = (↑(Units.map (expand 2 (by decide)).toMonoidHom D) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [D, map_mul, map_div, map_pow, expand_eulerUnit]
  rw [hCe, hDe] at h3
  have h3' : (↑((1 : Pˣ) / u 3 ^ 2) : P) = expand 2 (by decide) (C : P) +
      2 * (X * expand 2 (by decide) (X * (D : P))) := by
    rw [h3, map_mul, expand_X]
    ring
  exact h3'

private lemma even_J : cut 0 J = K := by
  have h2 : expand 2 (by decide) (↑(u 1 ^ 2) : P) = (↑(u 2 ^ 2) : P) := by
    change (↑(Units.map (expand 2 (by decide)).toMonoidHom (u 1 ^ 2)) : P) = _
    apply congrArg (fun v : Pˣ => (v : P))
    simp only [map_pow, expand_eulerUnit 2 1 (by decide) (by decide)]
  have hJ : J = ((↑(u 1 ^ 2) : P) * (↑((1 : Pˣ) / u 3 ^ 2) : P)) *
      expand 2 (by decide) (↑(u 1 ^ 2) : P) := by
    rw [h2, ← Units.val_mul, ← Units.val_mul]
    apply congrArg (fun v : Pˣ => (v : P))
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one]
    abel
  have hc : cut 0 ((↑(u 1 ^ 2) : P) * (↑((1 : Pˣ) / u 3 ^ 2) : P)) =
      (↑(u 4 / u 1 ^ 3) : P) * (↑(u 12 / u 3 ^ 5) : P) := by
    rw [square_dissection, inverse_three_dissection, even_product]
  rw [hJ, cut_mul_expand 0 (by decide), hc, ← Units.val_mul, ← Units.val_mul]
  apply congrArg (fun v : Pˣ => (v : P))
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow]
  abel

private lemma odd_K : cut 1 K =
    expand 6 (by decide) (↑(u 2 ^ 2 / u 1 ^ 2) : P) := by
  let D := u 4 * u 12 / u 6 ^ 2
  let d := u 2 * u 6 / u 3 ^ 2
  let A := u 8 ^ 2 * u 12 ^ 5 / (u 2 ^ 2 * u 4 * u 6 ^ 4 * u 24 ^ 2)
  let B := u 4 ^ 5 * u 24 ^ 2 / (u 2 ^ 4 * u 6 ^ 2 * u 8 ^ 2 * u 12)
  let a := u 4 ^ 2 * u 6 ^ 5 / (u 1 ^ 2 * u 2 * u 3 ^ 4 * u 12 ^ 2)
  let b := u 2 ^ 5 * u 12 ^ 2 / (u 1 ^ 4 * u 3 ^ 2 * u 4 ^ 2 * u 6)
  have hD : (D : P) = expand 2 (by decide) (d : P) := by
    change _ = (↑(Units.map (expand 2 (by decide)).toMonoidHom d) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [D, d, map_mul, map_div, map_pow, expand_eulerUnit]
  have hA : (A : P) = expand 2 (by decide) (a : P) := by
    change _ = (↑(Units.map (expand 2 (by decide)).toMonoidHom a) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [A, a, map_mul, map_div, map_pow, expand_eulerUnit]
  have hB : (B : P) = expand 2 (by decide) (b : P) := by
    change _ = (↑(Units.map (expand 2 (by decide)).toMonoidHom b) : P)
    apply congrArg (fun v : Pˣ => (v : P))
    simp (disch := omega) only [B, b, map_mul, map_div, map_pow, expand_eulerUnit]
  have hK : K = (↑((1 : Pˣ) / (u 1 * u 3)) : P) * expand 2 (by decide) (d : P) := by
    rw [← hD, ← Units.val_mul]
    apply congrArg (fun v : Pˣ => (v : P))
    calc
      _ = (((1 : Pˣ) / (u 1 * u 3)) * D) * (u 6 ^ 2 / u 3 ^ 4) := by
        dsimp only [D]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one]
        abel
      _ = _ := by rw [eulerUnit_four 3 (by decide)]; simp
  rw [hK, cut_mul_expand 1 (by decide), reciprocal_pair 1 (by decide),
    one_mul, pow_one, show (↑(u (8 * 1) ^ 2 * u (12 * 1) ^ 5 /
      (u (2 * 1) ^ 2 * u (4 * 1) * u (6 * 1) ^ 4 * u (24 * 1) ^ 2)) : P) = (A : P) by rfl,
    show (↑(u (4 * 1) ^ 5 * u (24 * 1) ^ 2 /
      (u (2 * 1) ^ 4 * u (6 * 1) ^ 2 * u (8 * 1) ^ 2 * u (12 * 1))) : P) = (B : P) by rfl,
    hA, hB, map_add, cut_expand_one, cut_X_expand_one, zero_add, ← Units.val_mul]
  have he : expand 6 (by decide) (↑(u 2 ^ 2 / u 1 ^ 2) : P) =
      (↑(u 12 ^ 2 / u 6 ^ 2) : P) := by
    change (↑(Units.map (expand 6 (by decide)).toMonoidHom (u 2 ^ 2 / u 1 ^ 2)) : P) = _
    apply congrArg (fun v : Pˣ => (v : P))
    simp only [map_div, map_pow, expand_eulerUnit 6 2 (by decide) (by decide),
      expand_eulerUnit 6 1 (by decide) (by decide)]
  rw [he]
  apply congrArg (fun v : Pˣ => (v : P))
  calc
    b * d = (u 12 ^ 2 / u 6 ^ 2) *
      (u 2 ^ 2 * u 2 ^ 4 / (u 1 ^ 4 * u 4 ^ 2)) * (u 6 ^ 2 / u 3 ^ 4) := by
      dsimp only [b, d]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_pow]
      abel
    _ = _ := by
      rw [eulerUnit_four 1 (by decide), eulerUnit_four 2 (by decide),
        eulerUnit_four 3 (by decide)]
      simp

@[expose] public section

/-- **$b_{4,9}(32n + 25)$ is divisible by $4$.** Let $b_{4,9}(n)$ be the number of partitions of
$n$ with no part divisible by $4$ or by $9$. For every natural number $n$,
$b_{4,9}(32n + 25) \equiv 0 \pmod 4$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 15 (`jis-2025-25.6.1-thm-15`). -/
public theorem regularPartitionCount_four_nine_thirtyTwo_mul_add_twentyFive (n : ℕ) :
    regularPartitionCount 4 9 (32 * n + 25) ≡ 0 [MOD 4] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h := congrArg (coeff (2 * n + 1)) odd_K
  rw [← even_J, ← even_H, ← odd_generating] at h
  rw [coeff_expand_of_not_dvd 6 (by decide) _ (by omega)] at h
  simp only [cut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_mk] at h
  have hindex : 2 * (2 * (2 * (2 * (2 * n + 1) + 1) + 0) + 0) + 1 =
      32 * n + 25 := by omega
  simpa only [hindex] using h

end

end MetaMathlibExt
