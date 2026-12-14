/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductLayer
public import MathlibExt.CategoryTheory.Limits.Shapes.CoproductSingleNonzero

/-!
# The actual single-layer diagonal

In total degree `n`, the layer at resolution degree `p` retains the original
row degree `n-p`. The identification uses the actual diagonal coproduct and
its retained coordinate, rather than a supplied total-to-row comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The retained coordinate of the original single-layer diagonal. -/
def resolutionLayerDiagonalPoint (p n : ℤ) :
    (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ)) ⁻¹' {n} :=
  ⟨(n - p, p), by change n - p + p = n; omega⟩

/-- The actual retained row coordinate, with its complete total-degree
equation. No comparison object is supplied as a premise. -/
def resolutionLayerTotalDegreeIsoOfSum (p q n : ℤ) (h : q + p = n) :
    letI := K.hasTotal_resolutionSingleLayer p
    ((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).X n ≅
      (K.flip.X p).X q := by
  letI := K.hasTotal_resolutionSingleLayer p
  let F := (K.resolutionSingleLayer p).toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)) n
  let i₀ : (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
    (ComplexShape.down ℤ)) ⁻¹' {n} := ⟨(q, p), h⟩
  have hF : ∀ i, i ≠ i₀ → IsZero (F i) := by
    intro i hi
    have hr : i.1.2 ≠ p := by
      intro hr
      apply hi
      apply Subtype.ext
      apply Prod.ext
      · have hn := i.2
        change i.1.1 + i.1.2 = n at hn
        change i.1.1 = q
        omega
      · exact hr
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) p
      ((K.X i.1.1).X p) i.1.2 hr
  exact coproductIsoOfSingleNonzero F i₀ hF ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p ((K.X q).X p)

/-- The original retained coprojection is the inverse of the total
comparison, with the original full degree equation. -/
@[simp]
theorem resolutionLayerTotalDegreeIsoOfSum_inv (p q n : ℤ) (h : q + p = n) :
    letI := K.hasTotal_resolutionSingleLayer p
    (K.resolutionLayerTotalDegreeIsoOfSum p q n h).inv =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p ((K.X q).X p)).inv ≫
        (K.resolutionSingleLayer p).ιTotal (ComplexShape.down ℤ) q p n h := rfl

/-- The forward comparison retains the original diagonal coordinate. -/
@[reassoc]
theorem ιTotal_resolutionLayerTotalDegreeIsoOfSum_hom
    (p q n : ℤ) (h : q + p = n) :
    letI := K.hasTotal_resolutionSingleLayer p
    (K.resolutionSingleLayer p).ιTotal (ComplexShape.down ℤ) q p n h ≫
        (K.resolutionLayerTotalDegreeIsoOfSum p q n h).hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p ((K.X q).X p)).hom := by
  letI := K.hasTotal_resolutionSingleLayer p
  apply (cancel_epi
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p ((K.X q).X p)).inv).1
  rw [← Category.assoc, ← resolutionLayerTotalDegreeIsoOfSum_inv,
    Iso.inv_hom_id, Iso.inv_hom_id]

private theorem layerDegreeIsoOfSum_index_transport
    (p n : ℤ) {q₁ q₂ : ℤ} (h₁ : q₁ + p = n) (h₂ : q₂ + p = n) (hq : q₁ = q₂) :
    letI := K.hasTotal_resolutionSingleLayer p
    (K.resolutionLayerTotalDegreeIsoOfSum p q₁ n h₁).inv =
      ((K.flip.X p).XIsoOfEq hq).hom ≫
        (K.resolutionLayerTotalDegreeIsoOfSum p q₂ n h₂).inv := by
  subst q₂
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]

/-- The actual layer total in degree `n` is the original row in degree
`n-p`, by the same original single coordinate. -/
def resolutionLayerTotalDegreeIso (p n : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    ((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).X n ≅
      (K.flip.X p).X (n - p) :=
  K.resolutionLayerTotalDegreeIsoOfSum p (n - p) n (by omega)

/-- The original translated-degree coordinate map and the retained
sum coordinate are the same actual map after their real index transport. -/
theorem resolutionLayerTotalDegreeIso_inv_index_transport (p q : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    (K.resolutionLayerTotalDegreeIso p (q + p)).inv =
      ((K.flip.X p).XIsoOfEq (show q + p - p = q by omega)).hom ≫
        (K.resolutionLayerTotalDegreeIsoOfSum p q (q + p) rfl).inv :=
  K.layerDegreeIsoOfSum_index_transport p (q + p) (by omega) rfl (by omega)

/-- The inverse retains the original diagonal coprojection and the
original single-object identification. -/
@[simp]
theorem resolutionLayerTotalDegreeIso_inv (p n : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    (K.resolutionLayerTotalDegreeIso p n).inv =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p
        ((K.X (n - p)).X p)).inv ≫
      (K.resolutionSingleLayer p).ιTotal (ComplexShape.down ℤ) (n - p) p n
        (by change n - p + p = n; omega) := rfl

/-- The original retained coprojection is carried to the original row
component identification. -/
@[reassoc]
theorem ιTotal_resolutionLayerTotalDegreeIso_hom (p n : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    (K.resolutionSingleLayer p).ιTotal (ComplexShape.down ℤ) (n - p) p n
        (by change n - p + p = n; omega) ≫
        (K.resolutionLayerTotalDegreeIso p n).hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p
        ((K.X (n - p)).X p)).hom := by
  letI := K.hasTotal_resolutionSingleLayer p
  apply (cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p
    ((K.X (n - p)).X p)).inv).1
  rw [← Category.assoc, ← resolutionLayerTotalDegreeIso_inv,
    Iso.inv_hom_id, Iso.inv_hom_id]

end HomologicalComplex₂
