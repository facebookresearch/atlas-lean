/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpCircularPermEGFEqPermEGF
import Mathlib.Tactic.NormNum

/-!
# Tests for the exponential of the circular permutation generating function

At excedance weight two, the exponential has coefficients `3/2` and `13/6`
in degrees two and three. The circular series excludes the empty permutation
and includes the singleton identity.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianExpCircularPermEGFEqPermEGF

open MetaMathlibExt PowerSeries

/-- The circular series has no empty permutation and includes its singleton. -/
public theorem circular_boundary_coefficients :
    coeff 0 (permExcedanceCycleEGF
      (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) (2 : ℚ) 1) = 0 ∧
    coeff 1 (permExcedanceCycleEGF
      (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) (2 : ℚ) 1) = 1 := by
  constructor
  · rw [coeff_permExcedanceCycleEGF]
    simp
  · rw [coeff_permExcedanceCycleEGF]
    simp [Finset.univ_unique, excedanceCount,
      Equiv.Perm.SameCycle.refl]

/-- Only the two single cycles contribute to the circular coefficient of degree three. -/
public theorem circular_coeff_three :
    coeff 3 (permExcedanceCycleEGF
      (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) (2 : ℚ) 1) = 1 := by
  rw [coeff_permExcedanceCycleEGF]
  simp only [one_pow, mul_one]
  have hsum : ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 3) => 0 < 3 ∧ ∀ i j, σ.SameCycle i j),
      (2 : ℕ) ^ excedanceCount 3 σ = 6 := by
    decide
  have hrat : ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 3) => 0 < 3 ∧ ∀ i j, σ.SameCycle i j),
      (2 : ℚ) ^ excedanceCount 3 σ = 6 := by
    exact_mod_cast hsum
  rw [hrat]
  norm_num [Nat.factorial, smul_eq_mul]

/-- At weight two, exponentiation accounts for all permutations of two points. -/
public theorem exponential_coeff_two :
    coeff 2 (subst (permExcedanceCycleEGF
      (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) (2 : ℚ) 1) (exp ℚ)) = 3 / 2 := by
  rw [exp_circularPermEGF_eq_permEGF, coeff_permExcedanceCycleEGF]
  simp only [one_pow, mul_one, Finset.filter_true]
  have hsum : ∑ σ : Equiv.Perm (Fin 2), (2 : ℕ) ^ excedanceCount 2 σ = 3 := by
    decide
  have hrat : ∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ = 3 := by
    exact_mod_cast hsum
  rw [hrat]
  norm_num [Nat.factorial, smul_eq_mul]

/-- At weight two, exponentiation accounts for all permutations of three points. -/
public theorem exponential_coeff_three :
    coeff 3 (subst (permExcedanceCycleEGF
      (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) (2 : ℚ) 1) (exp ℚ)) = 13 / 6 := by
  rw [exp_circularPermEGF_eq_permEGF, coeff_permExcedanceCycleEGF]
  simp only [one_pow, mul_one, Finset.filter_true]
  have hsum : ∑ σ : Equiv.Perm (Fin 3), (2 : ℕ) ^ excedanceCount 3 σ = 13 := by
    decide
  have hrat : ∑ σ : Equiv.Perm (Fin 3), (2 : ℚ) ^ excedanceCount 3 σ = 13 := by
    exact_mod_cast hsum
  rw [hrat]
  norm_num [Nat.factorial, smul_eq_mul]

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianExpCircularPermEGFEqPermEGF
