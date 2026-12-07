/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# The 2-dissection of the Euler quotient `f₃³ / f₁`

The theorem `f3_cube_div_f1_sub` is the denominator-cleared Euler-product identity.
Its proof specializes Ramanujan's theta product identity at `(q, q⁵)` and `(-q³, -q³)`,
evaluates the theta factors by the Jacobi triple product, and transfers the identity from
nonzero complex numbers of norm less than one to integer formal power series.

Statements from James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

private noncomputable abbrev E (q : ℂ) (k : ℕ) := eulerFunction (q ^ k)

private lemma norm_pow_small (q : ℂ) (h : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) h hk

private lemma euler_nonzero (q : ℂ) (h : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod h]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have he' : q ^ (n + 1) = 1 := by linear_combination -he
    have hn := pow_lt_one₀ (norm_nonneg q) h (Nat.succ_ne_zero n)
    rwa [← norm_pow, he', norm_one, lt_self_iff_false] at hn
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) h).mul_right ‖q‖

private lemma E_nonzero (q : ℂ) (h : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) : E q k ≠ 0 :=
  euler_nonzero _ (norm_pow_small q h k hk)

local notation "P" => QPochhammer.qPochhammerInfRaw

private lemma poch_pair (a q : ℂ) (h : ‖q‖ < 1) :
    P a q * P (-a) q = P (a ^ 2) (q ^ 2) := by
  have hp := (QPochhammer.hasProd_qPochhammerInf a q h).mul
    (QPochhammer.hasProd_qPochhammerInf (-a) q h)
  apply hp.unique
  exact (QPochhammer.hasProd_qPochhammerInf (a ^ 2) (q ^ 2)
    (norm_pow_small q h 2 two_ne_zero)).congr_fun fun n => by ring

private lemma poch_odd_minus (q : ℂ) (h : ‖q‖ < 1) :
    P q (q ^ 2) = E q 1 / E q 2 := by
  have hs := QPochhammer.qPochhammerInfRaw_split q q h 2
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one] at hs
  rw [← pow_two] at hs
  rw [QPochhammer.qPochhammerInfRaw_eq_eulerFunction h,
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (norm_pow_small q h 2 two_ne_zero)] at hs
  apply (eq_div_iff (E_nonzero q h 2 two_ne_zero)).mpr
  simpa only [E, pow_one] using hs.symm

private lemma poch_odd_plus (q : ℂ) (h : ‖q‖ < 1) :
    P (-q) (q ^ 2) = E q 2 ^ 2 / (E q 1 * E q 4) := by
  have hs := poch_pair q (q ^ 2) (norm_pow_small q h 2 two_ne_zero)
  rw [poch_odd_minus q h,
    poch_odd_minus (q ^ 2) (norm_pow_small q h 2 two_ne_zero)] at hs
  simp only [E, pow_one, ← pow_mul, Nat.reduceMul] at hs ⊢
  field_simp [euler_nonzero q h, E_nonzero q h 2 two_ne_zero,
    E_nonzero q h 4 (by decide)] at hs ⊢
  linear_combination hs

private lemma poch_odd_split (s q : ℂ) (h : ‖q‖ < 1) :
    P (s * q) (q ^ 2) =
      P (s * q) (q ^ 6) * P (s * q ^ 3) (q ^ 6) * P (s * q ^ 5) (q ^ 6) := by
  have hs := QPochhammer.qPochhammerInfRaw_split (s * q) (q ^ 2)
    (norm_pow_small q h 2 two_ne_zero) 3
  simpa only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, mul_one, ← pow_mul, Nat.reduceMul, mul_assoc, ← pow_succ',
    Nat.reduceAdd, pow_one] using hs

private lemma theta_powers (s q : ℂ) (h : ‖q‖ < 1) (hs : s * s = 1)
    (a b : ℕ) (hab : a + b ≠ 0) :
    ramanujanThetaRaw (s * q ^ a) (s * q ^ b) =
      E q (a + b) * P (-(s * q ^ a)) (q ^ (a + b)) *
        P (-(s * q ^ b)) (q ^ (a + b)) := by
  have he : (s * q ^ a) * (s * q ^ b) = q ^ (a + b) := by
    rw [mul_mul_mul_comm, hs, one_mul, pow_add]
  have ht := ramanujanThetaRaw_eq_qPochhammerInfRaw
    (a := s * q ^ a) (b := s * q ^ b) (he ▸ norm_pow_small q h (a + b) hab)
  rw [he, QPochhammer.qPochhammerInfRaw_eq_eulerFunction
    (norm_pow_small q h (a + b) hab)] at ht
  exact ht

private lemma theta_four_eight (q : ℂ) (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-q ^ 4) (-q ^ 8) = E q 4 := by
  have ht := theta_powers (-1) q h (by norm_num) 4 8 (by decide)
  have hs := QPochhammer.qPochhammerInfRaw_split (q ^ 4) (q ^ 4)
    (norm_pow_small q h 4 (by decide)) 3
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    mul_one, ← pow_mul, Nat.reduceMul, ← pow_add, Nat.reduceAdd] at hs
  rw [QPochhammer.qPochhammerInfRaw_eq_eulerFunction
    (norm_pow_small q h 4 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction
      (norm_pow_small q h 12 (by decide))] at hs
  simp only [neg_one_mul, neg_neg, Nat.reduceAdd] at ht
  rw [ht]
  dsimp only [E] at hs ⊢
  linear_combination -hs

private lemma theta_three_three (q : ℂ) (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-q ^ 3) (-q ^ 3) = E q 3 ^ 2 / E q 6 := by
  have ht := theta_powers (-1) q h (by norm_num) 3 3 (by decide)
  simp only [neg_one_mul, neg_neg, Nat.reduceAdd] at ht
  have hm := poch_odd_minus (q ^ 3) (norm_pow_small q h 3 (by decide))
  simp only [E, pow_one, ← pow_mul, Nat.reduceMul] at hm
  rw [ht, hm]
  field_simp [E_nonzero q h 6 (by decide)]

private lemma theta_two_ten (q : ℂ) (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-q ^ 2) (-q ^ 10) =
      E q 2 * E q 12 ^ 2 / (E q 4 * E q 6) := by
  have ht := theta_powers (-1) q h (by norm_num) 2 10 (by decide)
  simp only [neg_one_mul, neg_neg, Nat.reduceAdd] at ht
  have hs := poch_odd_split 1 (q ^ 2) (norm_pow_small q h 2 two_ne_zero)
  simp only [one_mul, ← pow_mul, Nat.reduceMul] at hs
  have hm2 := poch_odd_minus (q ^ 2) (norm_pow_small q h 2 two_ne_zero)
  have hm6 := poch_odd_minus (q ^ 6) (norm_pow_small q h 6 (by decide))
  simp only [E, pow_one, ← pow_mul, Nat.reduceMul] at hm2 hm6
  rw [hm2, hm6] at hs
  rw [ht]
  dsimp only [E] at hs ⊢
  field_simp [E_nonzero q h 4 (by decide), E_nonzero q h 6 (by decide),
    E_nonzero q h 12 (by decide)] at hs ⊢
  linear_combination -hs

private lemma theta_one_five (q : ℂ) (h : ‖q‖ < 1) :
    ramanujanThetaRaw q (q ^ 5) =
      E q 2 ^ 2 * E q 3 * E q 12 / (E q 1 * E q 4 * E q 6) := by
  have ht := theta_powers 1 q h (by norm_num) 1 5 (by decide)
  simp only [one_mul, pow_one, Nat.reduceAdd] at ht
  have hs := poch_odd_split (-1) q h
  simp only [neg_one_mul] at hs
  have hp1 := poch_odd_plus q h
  have hp3 := poch_odd_plus (q ^ 3) (norm_pow_small q h 3 (by decide))
  simp only [E, pow_one, ← pow_mul, Nat.reduceMul] at hp3
  rw [hp1, hp3] at hs
  rw [ht]
  dsimp only [E] at hs ⊢
  field_simp [euler_nonzero q h, E_nonzero q h 3 (by decide),
    E_nonzero q h 4 (by decide), E_nonzero q h 6 (by decide),
    E_nonzero q h 12 (by decide)] at hs ⊢
  linear_combination -hs

private lemma analytic_dissection (q : ℂ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    E q 2 ^ 2 * E q 3 ^ 3 * E q 4 * E q 12 -
      q * E q 1 * E q 2 ^ 2 * E q 12 ^ 4 = E q 1 * E q 4 ^ 4 * E q 6 ^ 2 := by
  have ht := ramanujanTheta_mul_of_mul_eq (a := q) (b := q ^ 5)
    (c := -q ^ 3) (d := -q ^ 3) hq
    (by simpa only [← pow_succ'] using norm_pow_small q h 6 (by decide)) (by ring)
  have h4 : q * -q ^ 3 = -q ^ 4 := by ring
  have h8 : q ^ 5 * -q ^ 3 = -q ^ 8 := by ring
  have h2 : -q ^ 3 / q = -q ^ 2 := by field_simp
  have h10 : q ^ 2 * q ^ 5 * -q ^ 3 = -q ^ 10 := by ring
  rw [h4, h8, h2, h10, theta_one_five q h, theta_three_three q h,
    theta_four_eight q h, theta_two_ten q h] at ht
  field_simp [E_nonzero q h 1 one_ne_zero, E_nonzero q h 4 (by decide),
    E_nonzero q h 6 (by decide)] at ht
  linear_combination ht

open UpperHalfPlane Function

local notation "𝕢" => Periodic.qParam 1

/-- **2-dissection of $f_3^3 / f_1$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2^2 f_3^3 f_4 f_{12} - q f_1 f_2^2 f_{12}^4 = f_1 f_4^4 f_6^2$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_2^2 f_4 f_{12}$ shows that this is equivalent to
$f_3^3 / f_1 - q f_{12}^3 / f_4 = f_4^3 f_6^2 / (f_2^2 f_{12})$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 15 (`jis-2024-24.4.7-lem-15`). -/
public theorem f3_cube_div_f1_sub :
    𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12
      - X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4 =
      𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2
    := by
  let ι := Int.castRingHom ℂ
  let A (k : ℕ) := map ι (𝔣 k)
  have he (k : ℕ) (hk : k ≠ 0) (τ : ℍ) :
      HasSum (fun n : ℕ ↦ coeff n (A k) * 𝕢 τ ^ n) (E (𝕢 τ) k) := by
    simp only [A, coeff_map, ι]
    rw [qEulerProduct_eq_expand k hk]
    have h := norm_pow_small (𝕢 τ) (Periodic.norm_qParam_lt_one one_pos τ.im_pos) k hk
    have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
    apply (inj.hasSum_iff ?_).mp
    · refine (hasSum_eulerFunction_pentagonalSeries h).congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
      congr 1
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨m, rfl⟩ := hn
        simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
      · simp [coeff_pentagonalSeries_eq_zero _ hn]
    · intro n hn
      have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
      simp [coeff_expand_of_not_dvd _ _ _ hd]
  let mul := ModularCurve.hasSum_qParam_mul 1 one_pos
  have h22 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (A 2 ^ 2) * 𝕢 τ ^ n)
      (E (𝕢 τ) 2 ^ 2) := by
    simpa only [← pow_two] using mul (A 2) (A 2) _ _ (he 2 two_ne_zero) (he 2 two_ne_zero)
  have h32 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (A 3 ^ 2) * 𝕢 τ ^ n)
      (E (𝕢 τ) 3 ^ 2) := by
    simpa only [← pow_two] using mul (A 3) (A 3) _ _ (he 3 (by decide)) (he 3 (by decide))
  have h33 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (A 3 ^ 3) * 𝕢 τ ^ n)
      (E (𝕢 τ) 3 ^ 3) := by
    simpa only [← pow_succ] using mul (A 3 ^ 2) (A 3) _ _ h32 (he 3 (by decide))
  have h42 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (A 4 ^ 2) * 𝕢 τ ^ n)
      (E (𝕢 τ) 4 ^ 2) := by
    simpa only [← pow_two] using mul (A 4) (A 4) _ _ (he 4 (by decide)) (he 4 (by decide))
  have h44 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (A 4 ^ 4) * 𝕢 τ ^ n)
      (E (𝕢 τ) 4 ^ 4) := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using mul (A 4 ^ 2) (A 4 ^ 2) _ _ h42 h42
  have h62 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (A 6 ^ 2) * 𝕢 τ ^ n)
      (E (𝕢 τ) 6 ^ 2) := by
    simpa only [← pow_two] using mul (A 6) (A 6) _ _ (he 6 (by decide)) (he 6 (by decide))
  have h122 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (A 12 ^ 2) * 𝕢 τ ^ n)
      (E (𝕢 τ) 12 ^ 2) := by
    simpa only [← pow_two] using mul (A 12) (A 12) _ _ (he 12 (by decide)) (he 12 (by decide))
  have h124 : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (A 12 ^ 4) * 𝕢 τ ^ n)
      (E (𝕢 τ) 12 ^ 4) := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
      mul (A 12 ^ 2) (A 12 ^ 2) _ _ h122 h122
  have hX : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ coeff n (map ι X) * 𝕢 τ ^ n) (𝕢 τ) := by
    intro τ
    simpa +contextual [map_X, coeff_X, apply_ite, ite_mul] using
      hasSum_ite_eq (1 : ℕ) (𝕢 τ)
  have main := mul (A 2 ^ 2 * A 3 ^ 3 * A 4) (A 12) _ _
    (mul (A 2 ^ 2 * A 3 ^ 3) (A 4) _ _
      (mul (A 2 ^ 2) (A 3 ^ 3) _ _ h22 h33) (he 4 (by decide))) (he 12 (by decide))
  have corr := mul (map ι X * A 1 * A 2 ^ 2) (A 12 ^ 4) _ _
    (mul (map ι X * A 1) (A 2 ^ 2) _ _
      (mul (map ι X) (A 1) _ _ hX (he 1 one_ne_zero)) h22) h124
  have rhs := mul (A 1 * A 4 ^ 4) (A 6 ^ 2) _ _
    (mul (A 1) (A 4 ^ 4) _ _ (he 1 one_ne_zero) h44) h62
  let F := 𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12 -
    X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4 - 𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2
  have hsum (τ : ℍ) : HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * 𝕢 τ ^ n) 0 := by
    have h := analytic_dissection (𝕢 τ) (Periodic.qParam_ne_zero _)
      (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa only [F, A, ← map_mul, ← map_pow, coeff_map, map_sub, Int.cast_sub,
      ι, Int.coe_castRingHom, sub_mul, h, sub_self] using
      ((main τ).sub (corr τ)).sub (rhs τ)
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := fun n ↦ (F.coeff n : ℂ))
    one_pos han (fun τ ↦ by simpa [smul_eq_mul] using hsum τ)
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  have hF : F = 0 := by
    apply PowerSeries.ext
    intro n
    have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ)
      (c := fun n ↦ (F.coeff n : ℂ)) n).mp (congrFun hz n)
    simpa using hc
  exact sub_eq_zero.mp hF

end

end MetaMathlibExt
