/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Geometry.EuclideanPrefixBounds

open MathlibExt.Geometry.EuclideanPrefixBounds
open scoped BigOperators ENNReal

-- A vector alone with total sum zero must vanish, so no positive radius is needed.
example (d : ℕ) : steinitzConstantAtLength d 1 = 0 := by
  apply le_antisymm _ bot_le
  apply sInf_le
  intro x _ hsum
  have hx : ∀ i, x i = 0 := by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simpa [Finset.univ_unique] using hsum
  exact ⟨Equiv.refl _, fun k _ => by simp [hx]⟩

-- Without the zero-sum constraint, a length-one unit vector has signed norm one.
private lemma signedConstantOne : signedSeriesConstantAtLength 1 1 = 1 := by
  apply le_antisymm
  · apply sInf_le
    intro x hx
    refine ⟨fun _ => true, ?_⟩
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      have he : k = 0 := by omega
      subst k
      have hle : ‖x 0‖ₑ ≤ (1 : ℝ≥0∞) := by
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (hx 0)).trans_eq ENNReal.ofReal_one
      simpa [Finset.univ_unique] using hle
  · apply le_sInf
    intro r hr
    let u := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)
    have hnorm : ‖u‖ = 1 := by simp [u]
    obtain ⟨sign, hsign⟩ := hr (fun _ => u) (fun _ => hnorm.le)
    have hp := hsign 1 le_rfl
    cases h : sign 0 <;> simpa [Finset.univ_unique, h, hnorm, ← ofReal_norm] using hp

-- The uniform constant includes the length-one obstruction.
example : (1 : ℝ≥0∞) ≤ signedSeriesConstant 1 := by
  apply le_iSup_of_le (0 : ℕ)
  simpa only [Nat.zero_add, signedConstantOne] using (le_rfl : (1 : ℝ≥0∞) ≤ 1)
