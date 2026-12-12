/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Projective.Horseshoe
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Exact transport of the actual projective horseshoe data

An exact additive functor preserving projectives maps each actual
resolution and both original horseshoe maps. Native mapped resolution
morphisms retain the same augmentation equations. Exactness gives the
same short exact row after mapping. No strict zero-column normalization
or chosen comparison isomorphism is asserted.

For an exact right adjoint to an exact left adjoint, the opposite functor
has the required projective-preservation property. These data can be used
by the existing raw integer two-horseshoe structure.
-/

@[expose] public noncomputable section

universe uC vC uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution.HorseshoeData

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ShortComplex C} {hS : S.ShortExact}
  {P₁ : ProjectiveResolution S.X₁} {P₃ : ProjectiveResolution S.X₃}

private def leftResolutionHom (H : HorseshoeData hS P₁ P₃) :
    ProjectiveResolution.Hom P₁ H.middle S.f where
  hom := H.i
  hom_f_zero_comp_π_f_zero := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom H.i_augmentation 0

private def rightResolutionHom (H : HorseshoeData hS P₁ P₃) :
    ProjectiveResolution.Hom H.middle P₃ S.g where
  hom := H.p
  hom_f_zero_comp_π_f_zero := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom H.p_augmentation 0

variable (F : C ⥤ D) [F.Additive] [F.PreservesProjectiveObjects]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "Fc" => F.mapHomologicalComplex (.down ℕ)

/-- Exact transport keeps the actual middle resolution and the actual
left/right maps, together with their original augmentation equations. -/
def mapExact (H : HorseshoeData hS P₁ P₃) :
    HorseshoeData (hS.map_of_exact F) (F.mapProjectiveResolution P₁)
      (F.mapProjectiveResolution P₃) where
  middle := F.mapProjectiveResolution H.middle
  i := (F.mapProjectiveResolutionHom (leftResolutionHom H)).hom
  p := (F.mapProjectiveResolutionHom (rightResolutionHom H)).hom
  zero := by
    change Fc.map H.i ≫ Fc.map H.p = 0
    rw [← Fc.map_comp, H.zero, Fc.map_zero]
  shortExact := by
    have h := H.shortExact.map_of_exact Fc
    change (ShortComplex.mk (Fc.map H.i) (Fc.map H.p) _).ShortExact
    exact h
  i_augmentation := (F.mapProjectiveResolutionHom (leftResolutionHom H)).hom_comp_π
  p_augmentation := (F.mapProjectiveResolutionHom (rightResolutionHom H)).hom_comp_π

@[simp]
theorem mapExact_i (H : HorseshoeData hS P₁ P₃) : (mapExact F H).i = Fc.map H.i := rfl

@[simp]
theorem mapExact_p (H : HorseshoeData hS P₁ P₃) : (mapExact F H).p = Fc.map H.p := rfl

/-- The actual mapped short exact/projective row earns endpoint
coordinates. No equality with an arbitrary previous coordinate choice
is a premise or conclusion. -/
def mapExactSpec (H : HorseshoeData hS P₁ P₃) : (mapExact F H).Spec := (mapExact F H).spec

section ExactRightAdjoint

variable {L : D ⥤ C} {R : C ⥤ D} [R.Additive] (adj : L ⊣ R)
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

local instance : L.Additive := adj.left_adjoint_additive

local instance : R.op.PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj.op

/-- The opposite of the exact right adjoint maps the actual injective
horseshoe data, viewed as projective data in the opposite category.
Projective preservation is earned from the exact left adjoint. -/
def mapExactRightAdjoint {T : ShortComplex Cᵒᵖ} {hT : T.ShortExact}
    {I₁ : ProjectiveResolution T.X₁} {I₃ : ProjectiveResolution T.X₃}
    (H : HorseshoeData hT I₁ I₃) :
    HorseshoeData (hT.map_of_exact R.op) (R.op.mapProjectiveResolution I₁)
      (R.op.mapProjectiveResolution I₃) :=
  mapExact R.op H

end ExactRightAdjoint

end CategoryTheory.ProjectiveResolution.HorseshoeData
