/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SurvivalOfFlattest

/-! # Tests for the sharp peak and middle Hamming class -/

open WantedExt.Biology.SurvivalOfFlattestWanted

-- At length one the peak takes precedence over the coincident middle class.
example (δ σ : ℝ) : sharpPeakPlateauFitness δ σ (fun _ : Fin 1 ↦ false) = δ := by
  simp [sharpPeakPlateauFitness]

-- At length two the three fitness classes are distinct.
example (δ σ : ℝ) : sharpPeakPlateauFitness δ σ ![true, false] = σ ∧
    sharpPeakPlateauFitness δ σ ![true, true] = 1 := by
  have h₁ : ![true, false] ≠ (fun _ : Fin 2 ↦ false) := by decide
  have h₂ : ![true, true] ≠ (fun _ : Fin 2 ↦ false) := by decide
  have hd₁ : hammingDist ![true, false] (fun _ : Fin 2 ↦ false) = 1 := by decide
  have hd₂ : hammingDist ![true, true] (fun _ : Fin 2 ↦ false) = 2 := by decide
  simp [sharpPeakPlateauFitness, h₁, h₂, hd₁, hd₂]

-- A uniform kernel at q = 1/2, including when the two input words coincide.
private theorem half_kernel {ℓ : ℕ} (u v : Fin ℓ → Bool) :
    mutationKernel (1 / 2) u v = (1 / 2 : ℝ) ^ ℓ := by
  have hd : hammingDist u v ≤ ℓ := by simpa using hammingDist_le_card_fintype (x := u) (y := v)
  norm_num only [mutationKernel, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [← pow_add, Nat.add_sub_of_le hd]

-- Uniform mass is a normalized equilibrium on the four words when every kernel entry is 1/4.
example (δ σ : ℝ) : IsSharpPeakPlateauEquilibrium (ℓ := 2) δ σ (1 / 2)
    (∑ v : Fin 2 → Bool, sharpPeakPlateauFitness δ σ v / 4) (fun _ ↦ 1 / 4) := by
  refine ⟨fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · norm_num [Fintype.card_pi]
  · simp [div_eq_mul_inv]
  · intro v
    simp_rw [half_kernel]
    norm_num [← Finset.sum_mul, div_eq_mul_inv, mul_comm]
    rw [Finset.mul_sum]

-- The plateau parameter is still uniquely determined when the peak has baseline fitness.
example (a σ : ℝ) (ha : 0 < a) (hσ : 1 < σ) : ∃! L, IsPlateauEigenvalue a σ L := by
  obtain ⟨L, hL, huniq, _⟩ := survival_of_flattest a 1 σ ha le_rfl hσ
  exact ⟨L, hL, huniq⟩

-- A point mass at either middle word has full plateau mass.
example (v : Fin 2 → Bool) (hv : hammingDist v (fun _ ↦ false) = 1) :
    plateauMass (fun u ↦ if u = v then 1 else 0) = 1 := by
  classical
  unfold plateauMass
  rw [Finset.sum_eq_single v]
  · simp [hv]
  · intro u _ huv
    simp [huv]
  · simp

example (a : ℝ) (n : ℕ) : plateauSeriesTerm a n 1 = (a * n) ^ 2 / 4 := by
  norm_num [plateauSeriesTerm]
