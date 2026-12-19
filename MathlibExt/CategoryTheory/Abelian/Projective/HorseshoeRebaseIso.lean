/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Projective.Horseshoe
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Rebasing the actual horseshoe augmentations

An isomorphism of the resolved object changes only the augmentation of a
projective resolution. An isomorphism of short complexes therefore rebases
all three augmentations of an actual horseshoe. Its resolution complexes,
inclusion, projection and endpoint coordinates stay the same.

This is used to identify exact images of the original integer CE sequences
with the corresponding sequences of the mapped input. It imposes no
zero-column normalization on the source horseshoe.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Rebase the resolved object along an isomorphism, retaining the actual
resolution complex and postcomposing only its original augmentation. -/
def rebaseAlongIso {X Y : C} (P : ProjectiveResolution Y) (e : X ≅ Y) :
    ProjectiveResolution X where
  complex := P.complex
  projective := P.projective
  hasHomology := P.hasHomology
  π := P.π ≫ (ChainComplex.single₀ C).map e.inv
  quasiIso := inferInstance

@[simp]
theorem rebaseAlongIso_complex {X Y : C} (P : ProjectiveResolution Y) (e : X ≅ Y) :
    (P.rebaseAlongIso e).complex = P.complex := rfl

@[simp]
theorem rebaseAlongIso_π {X Y : C} (P : ProjectiveResolution Y) (e : X ≅ Y) :
    (P.rebaseAlongIso e).π = P.π ≫ (ChainComplex.single₀ C).map e.inv := rfl

/-- The forward object chart recovers the unchanged original augmentation. -/
@[reassoc]
theorem rebaseAlongIso_π_chart {X Y : C} (P : ProjectiveResolution Y) (e : X ≅ Y) :
    (P.rebaseAlongIso e).π ≫ (ChainComplex.single₀ C).map e.hom = P.π := by
  rw [rebaseAlongIso_π, Category.assoc, ← (ChainComplex.single₀ C).map_comp,
    e.inv_hom_id, Functor.map_id, Category.comp_id]

namespace HorseshoeData

variable {S T : ShortComplex C} {hS : S.ShortExact}
  {P₁ : ProjectiveResolution S.X₁} {P₃ : ProjectiveResolution S.X₃}

/-- Rebase an actual horseshoe along a short-complex isomorphism. The
underlying resolution row is literally unchanged; the two augmentation
squares follow from the inverse isomorphism's original two squares. -/
def rebaseAlongShortComplexIso (H : HorseshoeData hS P₁ P₃)
    (hT : T.ShortExact) (e : T ≅ S) :
    HorseshoeData hT
      (P₁.rebaseAlongIso ((ShortComplex.π₁ : ShortComplex C ⥤ C).mapIso e))
      (P₃.rebaseAlongIso ((ShortComplex.π₃ : ShortComplex C ⥤ C).mapIso e)) where
  middle := H.middle.rebaseAlongIso ((ShortComplex.π₂ : ShortComplex C ⥤ C).mapIso e)
  i := H.i
  p := H.p
  zero := H.zero
  shortExact := H.shortExact
  i_augmentation := by
    change H.i ≫ H.middle.π ≫ (ChainComplex.single₀ C).map e.inv.τ₂ =
      (P₁.π ≫ (ChainComplex.single₀ C).map e.inv.τ₁) ≫ (ChainComplex.single₀ C).map T.f
    rw [← Category.assoc, H.i_augmentation, Category.assoc,
      ← (ChainComplex.single₀ C).map_comp, ← e.inv.comm₁₂,
      (ChainComplex.single₀ C).map_comp, ← Category.assoc]
  p_augmentation := by
    change H.p ≫ P₃.π ≫ (ChainComplex.single₀ C).map e.inv.τ₃ =
      (H.middle.π ≫ (ChainComplex.single₀ C).map e.inv.τ₂) ≫ (ChainComplex.single₀ C).map T.g
    rw [← Category.assoc, H.p_augmentation, Category.assoc,
      ← (ChainComplex.single₀ C).map_comp, ← e.inv.comm₂₃,
      (ChainComplex.single₀ C).map_comp, ← Category.assoc]

@[simp]
theorem rebaseAlongShortComplexIso_i (H : HorseshoeData hS P₁ P₃)
    (hT : T.ShortExact) (e : T ≅ S) :
    (H.rebaseAlongShortComplexIso hT e).i = H.i := rfl

@[simp]
theorem rebaseAlongShortComplexIso_p (H : HorseshoeData hS P₁ P₃)
    (hT : T.ShortExact) (e : T ≅ S) :
    (H.rebaseAlongShortComplexIso hT e).p = H.p := rfl

/-- Rebasing retains the actual endpoint coordinates, rather than
choosing a fresh splitting of the unchanged resolution row. -/
def rebaseAlongShortComplexIsoSpec (H : HorseshoeData hS P₁ P₃)
    (hT : T.ShortExact) (e : T ≅ S) (s : H.Spec) :
    (H.rebaseAlongShortComplexIso hT e).Spec where
  middleXIso := s.middleXIso
  i_f := s.i_f
  p_f := s.p_f

end HorseshoeData

end CategoryTheory.ProjectiveResolution
