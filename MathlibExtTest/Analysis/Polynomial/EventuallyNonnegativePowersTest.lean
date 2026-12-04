/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.EventuallyNonnegativePowers

/-! # Tests for the classification of eventually nonnegative polynomial powers -/

open Polynomial
open scoped BigOperators

private noncomputable def signedQuartic : ℝ[X] :=
  C 2 + C 3 * X + C 3 * X ^ 3 + C 2 * X ^ 4 - X ^ 2

private noncomputable def ofNatCoefficients (a : List ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range a.length, C (a.getD i 0 : ℝ) * X ^ i

private lemma coeff_ofNatCoefficients_nonneg (a : List ℕ) (n : ℕ) :
    0 ≤ (ofNatCoefficients a).coeff n := by
  rw [ofNatCoefficients, finsetSum_coeff]
  apply Finset.sum_nonneg
  intro i _
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> positivity

private lemma coeffs_nonneg_mul {p q : ℝ[X]} (hp : ∀ n, 0 ≤ p.coeff n)
    (hq : ∀ n, 0 ≤ q.coeff n) (n : ℕ) : 0 ≤ (p * q).coeff n := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i.1) (hq i.2)

private lemma signedQuartic_coeff_two : signedQuartic.coeff 2 = -1 := by
  norm_num [signedQuartic, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]

private lemma signedQuartic_eventuallyNonnegative : signedQuartic.EventuallyPowCoeffNonneg := by
  have hs : signedQuartic ^ 2 = ofNatCoefficients [4, 12, 5, 6, 27, 6, 5, 12, 4] := by
    norm_num [signedQuartic, ofNatCoefficients, Finset.sum_range_succ, List.getD, C_ofNat]
    ring
  have hc : signedQuartic ^ 3 =
      ofNatCoefficients [8, 36, 42, 27, 111, 126, 29, 126, 111, 27, 42, 36, 8] := by
    norm_num [signedQuartic, ofNatCoefficients, Finset.sum_range_succ, List.getD, C_ofNat]
    ring
  refine ⟨2, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases h₂ : m = 2
    · subst m
      rw [hs]
      exact coeff_ofNatCoefficients_nonneg _
    by_cases h₃ : m = 3
    · subst m
      rw [hc]
      exact coeff_ofNatCoefficients_nonneg _
    have he : m - 2 + 2 = m := by omega
    rw [← he, pow_add]
    apply coeffs_nonneg_mul (ih (m - 2) (by omega) (by omega))
    rw [hs]
    exact coeff_ofNatCoefficients_nonneg _

-- The quartic has a negative coefficient and a classification witness.
example : signedQuartic.coeff 2 < 0 ∧
    ∃ (k l : ℕ) (g : ℝ[X]), signedQuartic = X ^ k * g.comp (X ^ l) ∧
      g.StronglyPositiveOnCircles ∧ g.PositiveCoeffCover := by
  refine ⟨by rw [signedQuartic_coeff_two]; norm_num, ?_⟩
  apply (eventuallyPowCoeffNonneg_iff signedQuartic ?_).mp signedQuartic_eventuallyNonnegative
  rintro ⟨a, ha⟩
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff 2) ha
  norm_num [signedQuartic_coeff_two, coeff_C] at h

-- The negative index is covered by two copies of the positive index 1.
example : signedQuartic.OneSidedPositiveCoeffCover := by
  refine (oneSidedPositiveCoeffCover_iff_mem_closure (f := signedQuartic) ?_).mpr ?_
  · norm_num [signedQuartic, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
  intro n hn
  have h₂ : n = 2 := by
    by_contra h
    simp only [signedQuartic, coeff_sub, coeff_X_pow, ite_eq_right h, sub_zero, coeff_add,
      coeff_C, coeff_C_mul, coeff_X] at hn
    split_ifs at hn <;> norm_num at hn
  have h₁ : 1 ∈ AddSubmonoid.closure {j : ℕ | 0 < signedQuartic.coeff j} := by
    apply AddSubmonoid.subset_closure
    change 0 < signedQuartic.coeff 1
    norm_num [signedQuartic, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
  rw [h₂, show 2 = 1 + 1 by rfl]
  exact AddSubmonoid.add_mem _ h₁ h₁

-- A monomial with a positive coefficient uses the witness l = 0.
example : (C (2 : ℝ) * X ^ 3).EventuallyPowCoeffNonneg := by
  refine (eventuallyPowCoeffNonneg_iff _ ?_).mpr
    ⟨3, 0, C 1 + C 1 * X, ?_, stronglyPositiveOnCircles_C_add_C_mul_X zero_lt_one zero_lt_one,
      positiveCoeffCover_C_add_C_mul_X zero_lt_one zero_lt_one⟩
  · rintro ⟨a, ha⟩
    have h := congrArg (fun p : ℝ[X] ↦ p.coeff 3) ha
    norm_num [coeff_C_mul, coeff_C] at h
  · simp only [pow_zero, comp_one, eval_add, eval_C, eval_mul, eval_X, mul_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_comm (C (2 : ℝ))]

-- The top coefficient of each odd power of -X is -1.
example : ¬ (-X : ℝ[X]).EventuallyPowCoeffNonneg := by
  rintro ⟨M, hM⟩
  have h := hM (2 * M + 1) (by omega) (2 * M + 1)
  have ho : Odd (2 * M + 1) := ⟨M, rfl⟩
  rw [ho.neg_pow, coeff_neg, coeff_X_pow_self] at h
  norm_num at h

-- Zero is eventually nonnegative, but it cannot satisfy the classification conclusion.
example : (0 : ℝ[X]).EventuallyPowCoeffNonneg ∧
    ¬ ∃ (k l : ℕ) (g : ℝ[X]), 0 = X ^ k * g.comp (X ^ l) ∧
      g.StronglyPositiveOnCircles ∧ g.PositiveCoeffCover := by
  refine ⟨eventuallyPowCoeffNonneg_of_coeff_nonneg (by simp), ?_⟩
  rintro ⟨k, l, g, he, hg, _⟩
  have hEval : g.eval 1 = 0 := by
    simpa using (congrArg (fun p : ℝ[X] ↦ p.eval 1) he).symm
  have hStrict := hg.2 (-1) (Or.inr (by norm_num))
  have hr : ‖(-1 : ℂ)‖ = 1 := by
    rw [norm_neg]
    exact Complex.norm_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hr, hEval] at hStrict
  exact (not_lt_of_ge (norm_nonneg _)) hStrict

-- `X` has no negative coefficients and no positive constant coefficient.
example : (∀ n : ℕ, 0 ≤ (X : ℝ[X]).coeff n) ∧ ¬ (X : ℝ[X]).PositiveCoeffCover := by
  constructor
  · intro n
    rw [Polynomial.coeff_X]
    split_ifs <;> norm_num
  · intro h
    have h0 := h.1
    rw [Polynomial.coeff_X] at h0
    norm_num at h0

-- `1 + X` has eventually nonnegative coefficients, by the binomial formula.
example : ((1 + X : ℝ[X])).EventuallyPowCoeffNonneg := by
  refine ⟨0, fun m _ n => ?_⟩
  have hform : (1 + X : ℝ[X]) = X + C 1 := by rw [map_one, add_comm]
  rw [hform, Polynomial.coeff_X_add_C_pow]
  positivity

-- `1 - X` does not: its first coefficient at a high power is the negative of the exponent.
example : ¬ ((1 - X : ℝ[X])).EventuallyPowCoeffNonneg := by
  intro ⟨M, hM⟩
  have h := hM (M + 1) (by omega) 1
  have hform : ((1 - X : ℝ[X]) ^ (M + 1)).coeff 1 = -((M + 1 : ℕ) : ℝ) := by
    have hfactor : (1 - X : ℝ[X]) ^ (M + 1)
        = (-1 : ℝ[X]) ^ (M + 1) * (X + C (-1 : ℝ)) ^ (M + 1) := by
      rw [← mul_pow]
      congr 1
      simp
      ring
    have hneg1 : (-1 : ℝ[X]) = C (-1 : ℝ) := by simp
    rw [hfactor, hneg1, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    rw [show (-1 : ℝ) ^ (M + 1) * ((-1 : ℝ) ^ (M + 1 - 1) * ((M + 1).choose 1 : ℝ))
        = -((M + 1 : ℕ) : ℝ) from by
      rw [Nat.choose_one_right, ← mul_assoc]
      have hodd : Odd (2 * M + 1) := ⟨M, by ring⟩
      have hpow : (-1 : ℝ) ^ (M + 1) * (-1 : ℝ) ^ (M + 1 - 1) = -1 := by
        rw [← pow_add]
        have : M + 1 + (M + 1 - 1) = 2 * M + 1 := by omega
        rw [this, hodd.neg_one_pow]
      rw [hpow]
      norm_num]
  rw [hform] at h
  have : (0 : ℝ) ≤ -((M + 1 : ℕ) : ℝ) := h
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  linarith
