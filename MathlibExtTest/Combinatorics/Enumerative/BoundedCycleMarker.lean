/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.BoundedCycleMarker
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
-- Enable kernel evaluation of the cycle factorization on four labels.
import all Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Signed cycle marker at cutoffs two and three

On four labels the identity, a single transposition, and two disjoint transpositions
contribute $1,-12,12$ at excedance weight two and cycle weight minus one. Allowing
three-cycles adds $24$, counting also the singleton cycle on the remaining label.
-/

namespace MathlibExtTest.BoundedCycleMarker

open MetaMathlibExt PowerSeries

private noncomputable abbrev signedSum (r : ℕ) : ℤ :=
  ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r 4),
    2 ^ excedanceCount 4 σ * (-1) ^ cycleQuotientCount σ

private lemma enumerated : signedSum 2 = 1 ∧ signedSum 3 = 25 := by
  unfold signedSum
  simp_rw [cycleQuotientCount_eq]
  decide

private lemma fourth (r : ℕ) (a : ℤ) (ha : signedSum r = a) :
    coeff 4 (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) (2 : ℚ) (-1)) = a / 24 := by
  have h : ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r 4),
      (2 : ℚ) ^ excedanceCount 4 σ * (-1 : ℚ) ^ cycleQuotientCount σ = a := by
    unfold signedSum at ha
    exact_mod_cast ha
  rw [coeff_permExcedanceCycleEGF, h]
  norm_num [Nat.factorial, smul_eq_mul, div_eq_mul_inv, mul_comm]

example : coeff 4 (subst (-((X : PowerSeries ℚ) + X ^ 2)) (exp ℚ)) = (1 / 24 : ℚ) := by
  have h := rMinusAssociatedPermEGF_q_eq_exp (2 : ℚ) (-1) 2 (by decide)
  norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
  simp only [← map_mul] at h
  norm_num at h
  rw [neg_add_rev, ← h, fourth 2 1 enumerated.1]
  norm_num

-- Test the logarithm formulation: its argument need not be given in expanded polynomial form.
private lemma from_log (L : PowerSeries ℚ) (h₀ : constantCoeff L = 0)
    (hL : subst L (exp ℚ) = permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 3) 2 1) :
    coeff 4 (subst (-L) (exp ℚ)) = 25 / 24 := by
  have h := rMinusAssociatedPermEGF_q_eq_pow (2 : ℚ) (-1) 3 (by decide) L h₀ hL
  simp only [map_neg, map_one, neg_one_mul] at h
  rw [← h, fourth 3 25 enumerated.2]
  norm_num

example : coeff 4 (subst (-((X : PowerSeries ℚ) + X ^ 2 + X ^ 3)) (exp ℚ)) = (25 / 24 : ℚ) := by
  apply from_log _ (by simp)
  have h := rMinusAssociatedPermEGF_eq_exp (2 : ℚ) 3 (by decide)
  have hs : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  have two : (∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
    exact_mod_cast (show (∑ σ : Equiv.Perm (Fin 2), (2 : ℕ) ^ excedanceCount 2 σ) = 3 by decide)
  norm_num only [hs, Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    Finset.sum_singleton, two, Nat.factorial, smul_eq_mul] at h
  norm_num [excedanceCount, smul_eq_mul] at h
  simpa only [add_assoc] using h.symm

end MathlibExtTest.BoundedCycleMarker
