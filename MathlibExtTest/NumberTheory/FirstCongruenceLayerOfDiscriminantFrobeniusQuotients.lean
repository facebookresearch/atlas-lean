/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FirstCongruenceLayerOfDiscriminantFrobeniusQuotients

import Mathlib

open PowerSeries Finset

example :
    let D (y : PowerSeries ℤ) := ∏ i ∈ Icc 1 24, (1 - y ^ i) ^ 24
    ∃ W : PowerSeries ℤ, (D X) ^ 2 = (1 + 16 * W) * D (X ^ 2) ∧
      ∀ n : Fin 25, 0 < n.val → (¬(2 : ℤ) ∣ coeff n.val W ↔
        n.val ∈ ({1, 2, 4, 8, 9, 16, 18} : Finset ℕ)) := by
  intro D
  obtain ⟨_, W, h, sig, _⟩ :=
    MetaMathlibExt.first_congruence_layer_of_discriminant_frobenius_quotients
      2 1 24 (by decide) (by decide)
  refine ⟨W, ?_, ?_⟩
  · have v : (24 : ℕ).factorization 2 = 3 := by decide +kernel
    have scale : ((2 : ℕ) : PowerSeries ℤ) ^ (1 + (24 : ℕ).factorization 2) = 16 := by
      rw [v]; norm_num
    rw [scale] at h
    change (D X) ^ 2 = (1 + 16 * W) * D (X ^ 2) ^ 1 at h
    simpa only [pow_one] using h
  · intro n hn
    have H := sig n.val hn (by omega)
    have divTwo (x : ℤ) : (2 : ℤ) ∣ x ↔ (x : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).symm
    rw [divTwo, H]
    have invTwo (z : ZMod 2) : z⁻¹ = z := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z with rfl | rfl <;> simp
    have c : 24 / 2 ^ (24 : ℕ).factorization 2 = 3 := by decide +kernel
    simp only [invTwo, c, Nat.cast_ofNat]
    exact (by decide +kernel : ∀ j : Fin 25, 0 < j.val →
      (¬(-(3 : ZMod 2) * ∑ d ∈ j.val.divisors.filter (fun d ↦ ¬2 ∣ d), (d : ZMod 2)) = 0 ↔
        j.val ∈ ({1, 2, 4, 8, 9, 16, 18} : Finset ℕ))) n hn

example :
    let D (y : PowerSeries ℤ) := ∏ i ∈ Icc 1 12, (1 - y ^ i) ^ 24
    ∃ W : PowerSeries ℤ, (D X) ^ 9 = (1 + 27 * W) * (D (X ^ 3)) ^ 3 ∧
      (3 : ℤ) ∣ coeff 6 W ∧ ¬(3 : ℤ) ∣ coeff 12 W := by
  intro D
  obtain ⟨_, W, h, sig, _⟩ :=
    MetaMathlibExt.first_congruence_layer_of_discriminant_frobenius_quotients
      3 2 12 (by decide) (by decide)
  refine ⟨W, ?_, ?_⟩
  · have v : (24 : ℕ).factorization 3 = 1 := by decide +kernel
    have scale : ((3 : ℕ) : PowerSeries ℤ) ^ (2 + (24 : ℕ).factorization 3) = 27 := by
      rw [v]; norm_num
    rw [scale] at h
    exact h
  · have it (z : ZMod 3) : z⁻¹ = z := by
      rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1) z with rfl | rfl | rfl <;> simp
    have divThree (x : ℤ) : (3 : ℤ) ∣ x ↔ (x : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).symm
    rw [divThree, divThree, sig 6 (by decide) (by decide), sig 12 (by decide) le_rfl]
    simp only [it]; decide +kernel
