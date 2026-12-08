/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.RestrictionComposition

/-!
# Three-stage coherence of native cofiber restriction

The canonical outgoing-closed cofiber restriction comparison agrees
through three successive embeddings and their composite. The actual
closed-image map and homotopy transports agree through the same routes
when all three images are also incoming-closed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w₀ w₁ w₂ w₃

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂} {I₃ : Type w₃}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁}
  {c₂ : ComplexShape I₂} {c₃ : ComplexShape I₃}
  [DecidableRel c₀.Rel] [DecidableRel c₁.Rel] [DecidableRel c₂.Rel] [DecidableRel c₃.Rel]
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂) (e₃ : c₂.Embedding c₃)
  [e₁.IsTruncGE] [e₂.IsTruncGE] [e₃.IsTruncGE]
  {F G : HomologicalComplex C c₃} (φ : F ⟶ G)

/-- The direct native object comparison is the three successive
outgoing-closed cofiber restriction comparisons. -/
@[reassoc]
theorem restrictionIso_threeStage_anyShape :
    (restrictionIso φ ((e₁.comp e₂).comp e₃)).hom =
      HomologicalComplex.restrictionMap
          (HomologicalComplex.restrictionMap (restrictionIso φ e₃).hom e₂) e₁ ≫
        HomologicalComplex.restrictionMap
          (restrictionIso (HomologicalComplex.restrictionMap φ e₃) e₂).hom e₁ ≫
        (restrictionIso
          (HomologicalComplex.restrictionMap (HomologicalComplex.restrictionMap φ e₃) e₂) e₁).hom := by
  rw [restrictionIso_comp_anyShape (e₁.comp e₂) e₃ φ,
    restrictionIso_comp_anyShape e₁ e₂ (HomologicalComplex.restrictionMap φ e₃)]

variable [e₁.IsTruncLE] [e₂.IsTruncLE] [e₃.IsTruncLE]

/-- The existing closed-image cofiber map transport agrees through all
three actual native restriction comparisons. -/
theorem restrictCofiberMap_threeStage {K : HomologicalComplex C c₃}
    (f : homotopyCofiber φ ⟶ K) :
    restrictCofiberMap ((e₁.comp e₂).comp e₃) φ f =
      restrictCofiberMap e₁
        (HomologicalComplex.restrictionMap (HomologicalComplex.restrictionMap φ e₃) e₂)
        (restrictCofiberMap e₂ (HomologicalComplex.restrictionMap φ e₃)
          (restrictCofiberMap e₃ φ f)) := by
  rw [restrictCofiberMap_comp (e₁.comp e₂) e₃ φ f,
    restrictCofiberMap_comp e₁ e₂ (HomologicalComplex.restrictionMap φ e₃)
      (restrictCofiberMap e₃ φ f)]

/-- The actual homotopy components survive the three closed-image
restrictions through the canonical cofiber comparisons. -/
theorem restrictCofiberMapHomotopy_threeStage_hom {K : HomologicalComplex C c₃}
    {f g : homotopyCofiber φ ⟶ K} (h : Homotopy f g) (i j : I₀) :
    (restrictCofiberMapHomotopy ((e₁.comp e₂).comp e₃) φ h).hom i j =
      (restrictCofiberMapHomotopy e₁
        (HomologicalComplex.restrictionMap (HomologicalComplex.restrictionMap φ e₃) e₂)
        (restrictCofiberMapHomotopy e₂ (HomologicalComplex.restrictionMap φ e₃)
          (restrictCofiberMapHomotopy e₃ φ h))).hom i j := by
  exact (restrictCofiberMapHomotopy_comp_hom (e₁.comp e₂) e₃ φ h i j).trans
    (restrictCofiberMapHomotopy_comp_hom e₁ e₂ (HomologicalComplex.restrictionMap φ e₃)
      (restrictCofiberMapHomotopy e₃ φ h) i j)

end HomologicalComplex.homotopyCofiber
