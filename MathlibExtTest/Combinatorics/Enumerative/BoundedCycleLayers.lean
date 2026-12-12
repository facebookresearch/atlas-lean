/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

-- Make cycle factorization reducible for the independent finite enumeration below.
import all Mathlib.GroupTheory.Perm.Cycle.Factors
import MathlibExt.Combinatorics.Enumerative.BoundedCycleLayers
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

/-!
# The layer with two cycles on four labels

At cutoff two the possible lengths are two and two. Raising the cutoff to three
also permits a singleton and a three-cycle in either order in the squared cycle series.
-/

namespace MathlibExtTest.BoundedCycleLayers

open MetaMathlibExt PowerSeries

private noncomputable abbrev twoCycles (r : ℕ) := permExcedanceCycleEGF
  (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = 2) (2 : ℚ) 1

-- Use the logarithm clause at cutoff two, independently of the explicit-power clause.
example : coeff 4 (twoCycles 2) = 1 / 2 := by
  let B : PowerSeries ℚ := X + X ^ 2
  have hB : subst B (exp ℚ) = permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) 2 1 := by
    have h := rMinusAssociatedPermEGF_eq_exp (2 : ℚ) 2 (by decide)
    norm_num [Nat.factorial, smul_eq_mul, excedanceCount] at h
    simp only [← map_mul] at h
    norm_num at h
    exact h.symm
  have h := (rMinusAssociatedPermEGF_cycleCount_eq (2 : ℚ) 2 2 (by decide)).1 B (by simp [B]) hB
  change coeff 4 (permExcedanceCycleEGF _ (2 : ℚ) 1) = _
  have e : B ^ 2 = X ^ 2 + 2 • X ^ 3 + X ^ 4 := by simp [B, two_smul]; ring
  rw [h, e, coeff_smul]
  norm_num [coeff_X_pow, smul_eq_mul, Nat.factorial]

-- With a three-cycle allowed, the normalized coefficient increases by one.
example : coeff 4 (twoCycles 3) = 3 / 2 := by
  have small : (∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
    exact_mod_cast (show (∑ σ : Equiv.Perm (Fin 2), (2 : ℕ) ^ excedanceCount 2 σ) = 3 by decide)
  have hs : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  have h := (rMinusAssociatedPermEGF_cycleCount_eq (2 : ℚ) 3 2 (by decide)).2
  norm_num only [hs, Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    Finset.sum_singleton, small, Nat.factorial, smul_eq_mul] at h
  norm_num [excedanceCount, smul_eq_mul] at h
  have e : ((X : PowerSeries ℚ) + (X ^ 2 + X ^ 3)) ^ 2 =
      X ^ 2 + 2 • X ^ 3 + 3 • X ^ 4 + 2 • X ^ 5 + X ^ 6 := by
    simp only [nsmul_eq_mul]; ring
  change coeff 4 (permExcedanceCycleEGF _ (2 : ℚ) 1) = _
  rw [h, e]
  norm_num [coeff_X_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_one]

-- Check the unnormalized counts directly, without using the series or its closed form.
private noncomputable abbrev countFour (r : ℕ) := ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) =>
  IsRMinusAssociatedCyclePerm r 4 σ ∧ cycleQuotientCount σ = 2), 2 ^ excedanceCount 4 σ

example : countFour 2 = 12 ∧ countFour 3 = 36 := by
  unfold countFour
  simp_rw [cycleQuotientCount_eq]
  decide

end MathlibExtTest.BoundedCycleLayers
