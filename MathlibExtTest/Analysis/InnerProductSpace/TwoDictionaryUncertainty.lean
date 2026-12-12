/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.TwoDictionaryUncertainty
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Finset MathlibExt.Analysis.InnerProductSpace.DictionaryUncertainty
open scoped InnerProductSpace

namespace TwoDictionaryUncertaintyTest

-- With zero within-dictionary coherences one recovers the usual support-product bound.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m n : ℕ}
    (u : Fin m → E) (v : Fin n → E) (x : Fin m → ℂ) (y : Fin n → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (ha : dictionaryCoherence u = 0) (hb : dictionaryCoherence v = 0)
    (he : ∑ i, x i • u i = ∑ j, y j • v j) (hn : ∑ i, x i • u i ≠ 0) :
    1 ≤ dictionaryCoherence (Sum.elim u v) ^ 2 * (Function.support x).ncard *
      (Function.support y).ncard := by
  simpa [ha, hb] using two_dictionary_uncertainty u v x y hu hv he hn

private abbrev E := EuclideanSpace ℂ (Fin 4)
private noncomputable def flat : E := WithLp.toLp 2 (fun _ ↦ (1/2 : ℂ))
private noncomputable def u : Fin 2 → E := fun _ ↦ flat
private noncomputable def v (j : Fin 4) : E := EuclideanSpace.single j 1
private def x (i : Fin 2) : ℂ := if i = 0 then 1 else 0
private noncomputable def y (_ : Fin 4) : ℂ := 1/2

-- Two copies of the flat atom vs. the four coordinate vectors. The inactive duplicate
-- raises the concatenated coherence to one but does not increase the left support (one).
-- The cross-only constant 1/2 is sharp: (1/2)^2 · 1 · 4 = 1.
example : (Function.support x).ncard = 1 ∧ (Function.support y).ncard = 4 ∧
    (∑ i, x i • u i) = (∑ j, y j • v j) ∧ dictionaryCoherence (Sum.elim u v) = 1 ∧
    (∀ i j, ‖⟪u i, v j⟫_ℂ‖ = 1/2) ∧
    max 0 (1 - dictionaryCoherence u * (((Function.support x).ncard : ℝ) - 1)) *
        max 0 (1 - dictionaryCoherence v * (((Function.support y).ncard : ℝ) - 1)) =
      (1/2 : ℝ) ^ 2 * (Function.support x).ncard * (Function.support y).ncard := by
  have hu (i : Fin 2) : ‖u i‖ = 1 := by
    have h : ‖u i‖ ^ 2 = 1 := by norm_num [EuclideanSpace.norm_sq_eq, u, flat]
    nlinarith [norm_nonneg (u i)]
  have hv (j : Fin 4) : ‖v j‖ = 1 := by simp [v, EuclideanSpace.single]
  have hs : Function.support x = {0} := by ext i; simp [Function.mem_support, x]
  have ht : Function.support y = Set.univ := by ext i; norm_num [Function.mem_support, y]
  have hrep : (∑ i, x i • u i) = ∑ j, y j • v j := by
    ext k
    simp [x, y, u, v, flat, EuclideanSpace.single, Pi.single_apply]
  have hcross (i j) : ‖⟪u i, v j⟫_ℂ‖ = 1/2 := by
    norm_num [v, u, flat, EuclideanSpace.inner_single_right]
  have hV : dictionaryCoherence v = 0 := by
    apply le_antisymm ((dictionaryCoherence_le_iff v le_rfl).mpr ?_) NNReal.zero_le_coe
    intro i j hij
    simp [v, EuclideanSpace.inner_single_left, EuclideanSpace.single, hij]
  let D := Sum.elim u v
  have hD (j) : ‖D j‖ = 1 := by
    rcases j with i | j
    · exact hu i
    · exact hv j
  have hcat : dictionaryCoherence D = 1 := by
    apply le_antisymm ((dictionaryCoherence_le_iff _ (by norm_num)).mpr ?_) ?_
    · intro i j _; simpa only [hD, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (D i) (D j)
    · have h := (dictionaryCoherence_le_iff D (c := dictionaryCoherence D) NNReal.zero_le_coe).mp
        le_rfl
        (Sum.inl (0 : Fin 2)) (Sum.inl 1) (by decide)
      change ‖⟪u 0, u 0⟫_ℂ‖ ≤ _ at h
      simpa only [inner_self_eq_norm_sq_to_K, hu, one_pow, map_one, norm_one] using h
  refine ⟨by simp [hs], by simp [ht], hrep, hcat, hcross, ?_⟩
  norm_num [hs, ht, hV]

end TwoDictionaryUncertaintyTest
