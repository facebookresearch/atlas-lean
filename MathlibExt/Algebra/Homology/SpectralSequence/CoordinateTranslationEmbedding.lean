/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape
import Mathlib.Tactic

/-! # Coordinate translation as an actual native cohomological shape embedding -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CategoryTheory.SpectralSequence

/-- Translation by the original two integer coordinates. -/
def coordinateTranslation (t : ℤ × ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := p + t
  invFun p := p - t
  left_inv p := add_sub_cancel_right p t
  right_inv p := sub_add_cancel p t

@[simp]
theorem coordinateTranslation_apply (t p : ℤ × ℤ) : coordinateTranslation t p = p + t := rfl

@[simp]
theorem coordinateTranslation_symm_apply (t p : ℤ × ℤ) :
    (coordinateTranslation t).symm p = p - t := rfl

/-- Translation retains the actual cohomological differential vector in every native shape. -/
theorem coordinateTranslation_rel_iff (v t p q : ℤ × ℤ) :
    (ComplexShape.up' v).Rel p q ↔
      (ComplexShape.up' v).Rel (p - t) (q - t) := by
  change p + v = q ↔ (p - t) + v = q - t
  rw [sub_add_eq_add_sub]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (coordinateTranslation t).symm.injective h

/-- The inverse coordinate translation is the actual native restriction embedding,
so the translated position `p+t` reads the original position `p`. -/
def coordinateTranslationEmbedding (v t : ℤ × ℤ) :
    (ComplexShape.up' v).Embedding (ComplexShape.up' v) :=
  ComplexShape.Embedding.mk' _ _ (coordinateTranslation t).symm
    (coordinateTranslation t).symm.injective (coordinateTranslation_rel_iff v t)

instance coordinateTranslationEmbedding_isRelIff (v t : ℤ × ℤ) :
    (coordinateTranslationEmbedding v t).IsRelIff := by
  dsimp [coordinateTranslationEmbedding]
  infer_instance

@[simp]
theorem coordinateTranslationEmbedding_f (v t p : ℤ × ℤ) :
    (coordinateTranslationEmbedding v t).f p = p - t := rfl

/-- Every original predecessor and successor has a translated coordinate. -/
instance coordinateTranslationEmbedding_isTruncGE (v t : ℤ × ℤ) :
    (coordinateTranslationEmbedding v t).IsTruncGE where
  rel' p q h := (coordinateTranslation_rel_iff v t p q).2 h
  mem_next {j} {k'} _ := ⟨k' + t, by simp⟩

instance coordinateTranslationEmbedding_isTruncLE (v t : ℤ × ℤ) :
    (coordinateTranslationEmbedding v t).IsTruncLE where
  rel' p q h := (coordinateTranslation_rel_iff v t p q).2 h
  mem_prev {i'} {j} _ := ⟨i' + t, by simp⟩

theorem up'_prev (v p : ℤ × ℤ) : (ComplexShape.up' v).prev p = p - v :=
  (ComplexShape.up' v).prev_eq' (by change (p - v) + v = p; simp)

theorem up'_next (v p : ℤ × ℤ) : (ComplexShape.up' v).next p = p + v :=
  (ComplexShape.up' v).next_eq' rfl

@[simp]
theorem coordinateTranslationEmbedding_predecessor (v t p : ℤ × ℤ) :
    (coordinateTranslationEmbedding v t).f ((p + t) - v) = p - v := by
  simp only [coordinateTranslationEmbedding_f]
  abel

@[simp]
theorem coordinateTranslationEmbedding_position (v t p : ℤ × ℤ) :
    (coordinateTranslationEmbedding v t).f (p + t) = p := by simp

@[simp]
theorem coordinateTranslationEmbedding_successor (v t p : ℤ × ℤ) :
    (coordinateTranslationEmbedding v t).f ((p + t) + v) = p + v := by
  simp only [coordinateTranslationEmbedding_f]
  abel

end CategoryTheory.SpectralSequence
