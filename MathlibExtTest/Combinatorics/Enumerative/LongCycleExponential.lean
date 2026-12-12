/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.LongCycleExponential
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq

/-! # Permutations of six labels without fixed points or transpositions -/

namespace MetaMathlibExt.LongCycleSeriesTest

open Equiv Finset PowerSeries

private noncomputable abbrev allLong := permExcedanceCycleEGF (IsRAssociatedCyclePerm 2) (1 : ℚ) 1
private noncomputable abbrev circularLong := permExcedanceCycleEGF
  (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ 2 + 1 ≤ n) (1 : ℚ) 1

private lemma circular_coeff (n : ℕ) : coeff n circularLong =
    if 3 ≤ n then ((n.factorial : ℚ)⁻¹ * (n - 1).factorial) else 0 := by
  by_cases h : 3 ≤ n
  · have hc := congrArg (coeff n) (circularRCyclePermEGF_eq (1 : ℚ) n (by omega))
    rw [coeff_C_mul_X_pow] at hc
    simpa [circularLong, coeff_permExcedanceCycleEGF, h,
      Fintype.card_perm, Algebra.smul_def] using hc
  · simp [circularLong, coeff_permExcedanceCycleEGF, h]

-- Six is the first size at which two long cycles fit: 120 six-cycles and 40 pairs of triples.
example : (6 : ℕ).factorial * coeff 6 allLong = (160 : ℚ) := by
  have e : subst circularLong (exp ℚ) = allLong :=
    exp_circularRPlusPermEGF_eq_rAssociatedPermEGF (1 : ℚ) 2
  have hc0 : constantCoeff circularLong = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, circular_coeff]; decide
  have d := congrArg derivative e
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hc0), derivative_exp, e, mul_comm] at d
  have step (n : ℕ) : coeff (n + 1) allLong * (n + 1) =
      ∑ j ∈ range (n + 1), coeff (j + 1) circularLong * (j + 1) * coeff (n - j) allLong := by
    have h := congrArg (coeff n) d.symm
    rw [coeff_derivative, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦ coeff j (derivative circularLong) * coeff k allLong)] at h
    simpa only [coeff_derivative] using h
  have h0 : coeff 0 allLong = 1 := by
    rw [← e, coeff_zero_eq_constantCoeff_apply]
    exact (constantCoeff_subst_of_constantCoeff_zero hc0 (exp ℚ)).trans (by simp)
  have h1 := step 0; have h2 := step 1; have h3 := step 2; have h6 := step 5
  norm_num [sum_range_succ, circular_coeff, Nat.factorial, h0] at h1 h2 h3 h6 ⊢
  linarith

-- On the first admissible size the two 3-cycles have one and two excedances.
-- With weight 2 this coefficient is 6, not the unweighted count 2.
example : (3 : ℕ).factorial *
    coeff 3 (permExcedanceCycleEGF (IsRAssociatedCyclePerm 2) (2 : ℚ) 1) = 6 := by
  have eqP (σ : Perm (Fin 3)) : IsRAssociatedCyclePerm 2 3 σ ↔
      ((0 < (3 : ℕ) ∧ ∀ i j, σ.SameCycle i j) ∧ 3 = (3 : ℕ)) := by
    simpa using (LongCycleSeries.small_iff (r := 2) (n := 2) le_rfl σ)
  have hc := congrArg (coeff 3) (circularRCyclePermEGF_eq (2 : ℚ) 3 (by decide))
  rw [coeff_C_mul_X_pow] at hc
  have hu : (univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hsum : (∑ σ : Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
    rw [hu, sum_insert (by decide), sum_singleton]
    have a : excedanceCount 2 (1 : Perm (Fin 2)) = 0 := by decide
    have b : excedanceCount 2 (Equiv.swap 0 1) = 1 := by decide
    norm_num [a,b]
  have same : coeff 3 (permExcedanceCycleEGF (IsRAssociatedCyclePerm 2) (2 : ℚ) 1) =
      coeff 3 (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = 3)
        (2 : ℚ) 1) := by simp only [coeff_permExcedanceCycleEGF, eqP]
  rw [same, hc]; norm_num [hsum, Nat.factorial, Algebra.smul_def]

end MetaMathlibExt.LongCycleSeriesTest
