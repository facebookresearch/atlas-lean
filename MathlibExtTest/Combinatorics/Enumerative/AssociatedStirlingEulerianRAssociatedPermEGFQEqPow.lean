/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRAssociatedPermEGFQEqPow

/-! # Zero cycle weight and the singleton coefficient at either side of the cutoff -/

open MetaMathlibExt PowerSeries

example {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) (L : PowerSeries R)
    (h0 : constantCoeff L = 0)
    (h : subst L (exp R) = permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 0 = 1 := by
  rw [rAssociatedPermEGF_q_eq_pow x 0 r L h0 h, map_zero, zero_mul]
  let := HasUniqueDiv.of_module_rat R
  have hz : constantCoeff (0 : PowerSeries R) = 0 := map_zero _
  apply derivative.ext
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' hz)]
    simp
  · exact (constantCoeff_subst_of_constantCoeff_zero hz (exp R)).trans (by simp)

-- The only permutation on one point has one cycle and no excedances.
example (x q : ℚ) : coeff 1 (permExcedanceCycleEGF (IsRAssociatedCyclePerm 0) x q) = q ∧
    coeff 1 (permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) x q) = 0 := by
  have h₀ : IsRAssociatedCyclePerm 0 1 (1 : Equiv.Perm (Fin 1)) := by
    simp [IsRAssociatedCyclePerm]
  have h₁ : ¬ IsRAssociatedCyclePerm 1 1 (1 : Equiv.Perm (Fin 1)) := by decide
  have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
  have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 1)) = 1 := by rw [cycleQuotientCount_eq]; simp
  simp [coeff_permExcedanceCycleEGF, Finset.univ_unique, Finset.filter_singleton, h₀, h₁, he, hc]
