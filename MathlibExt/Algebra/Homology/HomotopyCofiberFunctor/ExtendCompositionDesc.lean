/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendCompositionHomotopy
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendDesc

/-!
# Maps out of cofibers under composite extension

For α : G → K and a specified null homotopy of φ ≫ α, the induced map
from Cφ to K extends through two incoming-closed embeddings or their
composite.

The extended null homotopies intertwine under the source and target
extension comparisons. The maps out of their cofibers agree under
the induced cofiber comparison and the extension comparison on K.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w₀ w₁ w₂

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  [DecidableRel c₀.Rel] [DecidableRel c₁.Rel] [DecidableRel c₂.Rel]
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂)
  [e₁.IsTruncLE] [e₂.IsTruncLE]
  {F G K : HomologicalComplex C c₀} (φ : F ⟶ G) (α : G ⟶ K)
  (H : Homotopy (φ ≫ α) 0)

/-- The specified null homotopy, extended successively or along the composite,
intertwines under the source and target extension comparisons. -/
@[reassoc]
theorem extendDescNullHomotopy_comp_hom (i₂ j₂ : I₂) :
    (HomologicalComplex.extendCompIso F e₁ e₂).hom.f i₂ ≫
        (extendDescNullHomotopy (e₁.comp e₂) φ α H).hom i₂ j₂ =
      (extendDescNullHomotopy e₂ (HomologicalComplex.extendMap φ e₁)
        (HomologicalComplex.extendMap α e₁) (extendDescNullHomotopy e₁ φ α H)).hom i₂ j₂ ≫
        (HomologicalComplex.extendCompIso K e₁ e₂).hom.f j₂ := by
  have h₁ : (extendDescNullHomotopy e₁ φ α H).hom = (H.extend e₁).hom := by
    funext i₁ j₁
    simp [extendDescNullHomotopy, Homotopy.trans, Homotopy.ofEq]
  have h₂ := congrArg (fun h => Homotopy.extend.hom e₂ h i₂ j₂) h₁
  change ((extendDescNullHomotopy e₁ φ α H).extend e₂).hom i₂ j₂ =
    ((H.extend e₁).extend e₂).hom i₂ j₂ at h₂
  have hdirect : (extendDescNullHomotopy (e₁.comp e₂) φ α H).hom i₂ j₂ =
      (H.extend (e₁.comp e₂)).hom i₂ j₂ := by
    simp [extendDescNullHomotopy, Homotopy.trans, Homotopy.ofEq]
  have hdouble :
      (extendDescNullHomotopy e₂ (HomologicalComplex.extendMap φ e₁)
        (HomologicalComplex.extendMap α e₁) (extendDescNullHomotopy e₁ φ α H)).hom i₂ j₂ =
        ((H.extend e₁).extend e₂).hom i₂ j₂ := by
    calc
      _ = ((extendDescNullHomotopy e₁ φ α H).extend e₂).hom i₂ j₂ := by
        simp [extendDescNullHomotopy, Homotopy.trans, Homotopy.ofEq]
      _ = _ := h₂
  rw [hdirect, hdouble]
  exact Homotopy.extend_comp_hom_naturality e₁ e₂ H i₂ j₂

/-- The maps out of cofibers defined by the two extended null homotopies
agree under the cofiber and target extension comparisons. -/
@[reassoc]
theorem extendDesc_comp :
    mapArrowHomAnyShape (extendCompArrowIso e₁ e₂ φ).hom ≫
        desc (HomologicalComplex.extendMap φ (e₁.comp e₂))
          (HomologicalComplex.extendMap α (e₁.comp e₂))
          (extendDescNullHomotopy (e₁.comp e₂) φ α H) =
      desc (HomologicalComplex.extendMap (HomologicalComplex.extendMap φ e₁) e₂)
        (HomologicalComplex.extendMap (HomologicalComplex.extendMap α e₁) e₂)
        (extendDescNullHomotopy e₂ (HomologicalComplex.extendMap φ e₁)
          (HomologicalComplex.extendMap α e₁) (extendDescNullHomotopy e₁ φ α H)) ≫
        (HomologicalComplex.extendCompIso K e₁ e₂).hom := by
  have hdirect : extendCofiberMap (e₁.comp e₂) φ (desc φ α H) =
      desc (HomologicalComplex.extendMap φ (e₁.comp e₂))
        (HomologicalComplex.extendMap α (e₁.comp e₂))
        (extendDescNullHomotopy (e₁.comp e₂) φ α H) :=
    extendIso_hom_desc_anyShape (e₁.comp e₂) φ α H
  have h₁ : extendCofiberMap e₁ φ (desc φ α H) =
      desc (HomologicalComplex.extendMap φ e₁) (HomologicalComplex.extendMap α e₁)
        (extendDescNullHomotopy e₁ φ α H) :=
    extendIso_hom_desc_anyShape e₁ φ α H
  have h₂ :
      extendCofiberMap e₂ (HomologicalComplex.extendMap φ e₁)
        (desc (HomologicalComplex.extendMap φ e₁) (HomologicalComplex.extendMap α e₁)
          (extendDescNullHomotopy e₁ φ α H)) =
        desc (HomologicalComplex.extendMap (HomologicalComplex.extendMap φ e₁) e₂)
          (HomologicalComplex.extendMap (HomologicalComplex.extendMap α e₁) e₂)
          (extendDescNullHomotopy e₂ (HomologicalComplex.extendMap φ e₁)
            (HomologicalComplex.extendMap α e₁) (extendDescNullHomotopy e₁ φ α H)) :=
    extendIso_hom_desc_anyShape e₂ (HomologicalComplex.extendMap φ e₁)
      (HomologicalComplex.extendMap α e₁) (extendDescNullHomotopy e₁ φ α H)
  have hc := extendCofiberMap_comp e₁ e₂ φ (desc φ α H)
  rw [hdirect, h₁, h₂] at hc
  exact hc

end HomologicalComplex.homotopyCofiber
