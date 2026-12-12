/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq

/-! # Tests for the cycle-count excedance generating function -/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq

-- The zero-cycle series is the constant series `1`.
example (x : ℚ) (L : PowerSeries ℚ) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 0) x 1 = 1 := by
  rw [permEGF_cycleCount_eq x 0 L hL0 hL]
  simp

-- The one-cycle series is the exponential logarithm itself.
example (x : ℚ) (L : PowerSeries ℚ) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1 = L := by
  rw [permEGF_cycleCount_eq x 1 L hL0 hL]
  simp

-- The one-cycle series has zero constant term.
example (x : ℚ) (L : PowerSeries ℚ) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    PowerSeries.coeff 0
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1) = 0 := by
  have h := congrArg (PowerSeries.coeff 0) (permEGF_cycleCount_eq x 1 L hL0 hL)
  rw [PowerSeries.coeff_smul, pow_one,
    PowerSeries.coeff_zero_eq_constantCoeff_apply L, hL0, smul_zero] at h
  exact h

-- The two-cycle series has zero constant term.
example (x : ℚ) (L : PowerSeries ℚ) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    PowerSeries.coeff 0
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 2) x 1) = 0 := by
  have h := congrArg (PowerSeries.coeff 0) (permEGF_cycleCount_eq x 2 L hL0 hL)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply (L ^ 2),
    map_pow, hL0, zero_pow (by norm_num : (2:ℕ) ≠ 0), smul_zero] at h
  exact h

-- The two-cycle series has `u^2` coefficient `1/2`: the one-point identity forces
-- `coeff 1 L = 1`, and the divided square then contributes `(1/2) * 1`.
example (x : ℚ) (L : PowerSeries ℚ) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    PowerSeries.coeff 2
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 2) x 1) = 1 / 2 := by
  have h1 : permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1 = L := by
    have h := permEGF_cycleCount_eq x 1 L hL0 hL
    simpa using h
  have hL1 : PowerSeries.coeff 1 L = 1 := by
    have hone : PowerSeries.coeff 1
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1) = 1 := by
      rw [coeff_permExcedanceCycleEGF]
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
      have huniq : ∀ σ : Equiv.Perm (Fin 1), cycleQuotientCount σ = 1 := by
        intro σ
        have hσ : σ = 1 := Subsingleton.elim _ _
        rw [hσ, cycleQuotientCount_eq]
        simp
      have hfilter : Finset.univ.filter
          (fun σ : Equiv.Perm (Fin 1) => cycleQuotientCount σ = 1) = Finset.univ :=
        Finset.filter_true_of_mem (fun σ _ => huniq σ)
      rw [hfilter, Finset.univ_unique, Finset.sum_singleton]
      have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
      simp [he]
    rw [h1] at hone
    exact hone
  have hc0 : PowerSeries.coeff 0 L = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hL0]
  have hsq : PowerSeries.coeff 2 (L ^ 2) = 1 := by
    rw [pow_two, PowerSeries.coeff_mul]
    have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [hanti]
    simp [hc0, hL1]
  have h2 := permEGF_cycleCount_eq x 2 L hL0 hL
  rw [h2, PowerSeries.coeff_smul, hsq]
  norm_num

-- The uniform-cycle theorem specializes to transpositions.
example (x : ℚ) :
    permExcedanceCycleEGF (IsRCyclePerm 2) x 1 =
      PowerSeries.subst
        (PowerSeries.C (((Nat.factorial 2 : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin (2 - 1)), x ^ excedanceCount (2 - 1) σ)) *
          PowerSeries.X ^ 2)
        (PowerSeries.exp ℚ) :=
  rCyclePermEGF_eq_exp x 2 (by decide)

-- The empty permutation contributes the constant coefficient.
example : PowerSeries.coeff 0
    (permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 1) = 1 := by
  rw [coeff_permExcedanceCycleEGF]
  have hp : IsRCyclePerm 3 0 (1 : Equiv.Perm (Fin 0)) := fun i => Fin.elim0 i
  simp [Finset.univ_unique, Finset.filter_singleton, hp, excedanceCount]

-- The unique transposition has excedance weight two and exponential coefficient one.
example : PowerSeries.coeff 2
    (permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 1) = 1 := by
  rw [coeff_permExcedanceCycleEGF]
  have h : (∑ σ ∈ Finset.univ.filter (IsRCyclePerm 2 2),
      (2 : ℚ) ^ excedanceCount 2 σ) = 2 := by decide +kernel
  simp only [one_pow, mul_one]
  rw [h]
  norm_num

-- No permutation of three points is a product of transpositions.
example : PowerSeries.coeff 3
    (permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 1) = 0 := by
  rw [coeff_permExcedanceCycleEGF]
  have h : (∑ σ ∈ Finset.univ.filter (IsRCyclePerm 2 3),
      (2 : ℚ) ^ excedanceCount 3 σ) = 0 := by decide +kernel
  simp only [one_pow, mul_one]
  rw [h]
  norm_num

-- The two circular permutations of three points have total excedance weight six.
example : PowerSeries.coeff 3
    (permExcedanceCycleEGF (IsRCyclePerm 3) (2 : ℚ) 1) = 1 := by
  rw [coeff_permExcedanceCycleEGF]
  have h : (∑ σ ∈ Finset.univ.filter (IsRCyclePerm 3 3),
      (2 : ℚ) ^ excedanceCount 3 σ) = 6 := by decide +kernel
  simp only [one_pow, mul_one]
  rw [h]
  norm_num [Nat.factorial]

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
