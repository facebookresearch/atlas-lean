/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SquareZeroProductRanks
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions

open Module LinearMap

namespace SquareZeroProductTest

private abbrev Realizes {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : End K V)
    (p q : ℕ) := ∃ B C : End K V, B ^ 2 = 0 ∧ C ^ 2 = 0 ∧ B * C = T ∧
      finrank K B.range = p ∧ finrank K C.range = q

private abbrev F := ZMod 2
private abbrev H := Fin 3 → F
private abbrev V₄ := F × H
private def firstLine : End F V₄ := inl F F H ∘ₗ fst F F H

private lemma firstLine_ranks (p q : ℕ) : Realizes firstLine p q ↔
    1 ≤ p ∧ 1 ≤ q ∧ 2 * p ≤ 4 ∧ 2 * q ≤ 4 := by
  have hr : finrank F firstLine.range = 1 := by
    rw [firstLine, range_comp_of_range_eq_top _ (range_eq_top.mpr fst_surjective),
      finrank_range_of_inj inl_injective, finrank_self]
  have hi : firstLine.range ⊓ firstLine.ker = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact show firstLine x = 0 from hx
  have hd : finrank F V₄ = 4 := by simp [V₄, H, finrank_prod]
  apply (firstLine.exists_mul_squareZero_iff_prescribedRanks p q).trans
  rw [hr, hi, finrank_bot, hd]
  simp

-- The product is fixed and nonzero: either factor may have the larger rank, or both may
-- have rank two. A factor of rank three is impossible on this space.
example : Realizes firstLine 1 2 ∧ Realizes firstLine 2 1 ∧ Realizes firstLine 2 2 ∧
    ¬ Realizes firstLine 3 1 := by
  simp only [firstLine_ranks]
  decide

-- The rank bounds alone do not suffice. On a plane the nonzero length-two shift has
-- image equal to kernel, both one-dimensional, so it has no square-zero factorization.
private def shift₂ : End ℚ (ℚ × ℚ) := inl ℚ ℚ ℚ ∘ₗ snd ℚ ℚ ℚ

example : ¬ ∃ B C : End ℚ (ℚ × ℚ), B ^ 2 = 0 ∧ C ^ 2 = 0 ∧ B * C = shift₂ := by
  have hr : finrank ℚ shift₂.range = 1 := by
    rw [shift₂, range_comp_of_range_eq_top _ (range_eq_top.mpr snd_surjective),
      finrank_range_of_inj inl_injective, finrank_self]
  have hle : shift₂.range ≤ shift₂.ker := range_le_ker_iff.mpr (LinearMap.ext fun _ => rfl)
  have hd : finrank ℚ (ℚ × ℚ) = 2 := by simp [finrank_prod]
  have hnk := shift₂.finrank_range_add_finrank_ker
  intro h
  have hh := shift₂.exists_mul_squareZero_iff_finrank.mp h
  rw [inf_eq_left.mpr hle, hr] at hh
  omega

-- One extra zero coordinate makes the same rank-one square-zero shift admissible.
private abbrev V₃ := ℚ × (ℚ × ℚ)
private def spare : End ℚ V₃ := inl ℚ ℚ (ℚ × ℚ) ∘ₗ (fst ℚ ℚ ℚ ∘ₗ snd ℚ ℚ (ℚ × ℚ))

example : Realizes spare 1 1 := by
  have hf : Function.Surjective (fst ℚ ℚ ℚ ∘ₗ snd ℚ ℚ (ℚ × ℚ)) := fun y => ⟨(0, y, 0), rfl⟩
  have hr : finrank ℚ spare.range = 1 := by
    rw [spare, range_comp_of_range_eq_top _ (range_eq_top.mpr hf),
      finrank_range_of_inj inl_injective, finrank_self]
  have hs : spare.range ≤ spare.ker := range_le_ker_iff.mpr (LinearMap.ext fun _ => rfl)
  have hd : finrank ℚ V₃ = 3 := by simp [V₃, finrank_prod]
  apply (spare.exists_mul_squareZero_iff_prescribedRanks 1 1).mpr
  rw [inf_eq_left.mpr hs, hr, hd]
  decide

-- Zero factors are allowed, including on a zero-dimensional space.
example : Realizes (0 : End F V₄) 0 2 := by
  apply ((0 : End F V₄).exists_mul_squareZero_iff_prescribedRanks 0 2).mpr
  rw [show range (0 : End F V₄) = ⊥ from range_zero, bot_inf_eq]
  simp [V₄, H, finrank_prod]

example : Realizes (0 : End ℚ (Fin 0 → ℚ)) 0 0 := by
  apply ((0 : End ℚ (Fin 0 → ℚ)).exists_mul_squareZero_iff_prescribedRanks 0 0).mpr
  simp

end SquareZeroProductTest
