/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientInfinity
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntFirstPageRow
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Coefficient maps through the translated resolution row

The adjacent-tail quotient maps to the original translated row. Its
degree projection is the original tail coordinate, so coefficient
naturality follows from the tail projection square. Native restriction
homology then retains the row degree and the existing phase comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD uI uJ

namespace HomologicalComplex₂.ResolutionProductTailCoefficient

variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- Native restriction homology preserves an arbitrary complex map, with the actual
predecessor, successor and degree identifications retained. -/
theorem restrictionCompare_naturality
    {I : Type uI} {J : Type uJ} {c : ComplexShape I} {c' : ComplexShape J}
    {X Y : HomologicalComplex D c'} (φ : X ⟶ Y) (e : c.Embedding c') [e.IsRelIff]
    (i j k : I) (hi : c.prev j = i) (hk : c.next j = k)
    {i' j' k' : J} (hi' : e.f i = i') (hj' : e.f j = j') (hk' : e.f k = k')
    (hip : c'.prev j' = i') (hkp : c'.next j' = k') :
    homologyMap (restrictionMap φ e) j ≫
        (Y.restrictionHomologyIso e i j k hi hk hi' hj' hk' hip hkp).hom =
      (X.restrictionHomologyIso e i j k hi hk hi' hj' hk' hip hkp).hom ≫ homologyMap φ j' := by
  let a := (shortComplexFunctor D c j).map (restrictionMap φ e)
  let b := (shortComplexFunctor D c' j').map φ
  let eX := (X.restriction e).isoSc' i j k hi hk ≪≫
    restriction.sc'Iso X e i j k hi' hj' hk' hip hkp ≪≫ (X.isoSc' i' j' k' hip hkp).symm
  let eY := (Y.restriction e).isoSc' i j k hi hk ≪≫
    restriction.sc'Iso Y e i j k hi' hj' hk' hip hkp ≪≫ (Y.isoSc' i' j' k' hip hkp).symm
  have hindex {s t : J} (h : s = t) :
      φ.f t ≫ (Y.XIsoOfEq h).inv = (X.XIsoOfEq h).inv ≫ φ.f s := by
    subst t
    simp only [XIsoOfEq_rfl, Iso.refl_inv, Category.comp_id, Category.id_comp]
  have h : a ≫ eY.hom = eX.hom ≫ b := by
    subst i k i' j' k'
    apply ShortComplex.Hom.ext
    · simpa [a, b, eX, eY, HomologicalComplex.isoSc', restriction.sc'Iso, restrictionXIso] using
        hindex hip
    · simp [a, b, eX, eY, HomologicalComplex.isoSc', restriction.sc'Iso, restrictionXIso]
    · simpa [a, b, eX, eY, HomologicalComplex.isoSc', restriction.sc'Iso, restrictionXIso] using
        hindex hkp
  simpa only [a, b, eX, eY, restrictionHomologyIso, homologyIsoSc', Iso.trans_hom,
    Iso.symm_hom, ShortComplex.homologyMapIso_hom, ShortComplex.homologyMapIso_inv,
    ShortComplex.homologyMap_comp, Category.assoc] using
      congrArg (fun f => ShortComplex.homologyMap f) h

/-- The actual adjacent-tail quotient is the translated original horizontal row. -/
def quotientTranslatedIso
    (B : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [B.HasTotal (.down ℤ)] (p : ℤ) :
    cokernel (B.dualResolutionTailMap p (p + 1) (by omega)) ≅
      (B.resolutionLayerTranslatedRow p).unop :=
  B.dualResolutionAdjacentQuotientIsoLayer p ≪≫ B.dualResolutionLayerTranslatedRowIso p

@[reassoc]
/-- The translated-row comparison retains the original diagonal tail projection. -/
theorem quotientTranslated_projection
    (B : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [B.HasTotal (.down ℤ)] (p n : ℤ) :
    (cokernel.π (B.dualResolutionTailMap p (p + 1) (by omega))).f n ≫
        (quotientTranslatedIso B p).hom.f n =
      B.dualResolutionTailDegreeProjection p (n - p) p n (by omega) := by
  letI := B.hasTotal_resolutionSingleLayer p
  letI := B.hasTotal_resolutionTail p
  change (cokernel.π (B.dualResolutionTailMap p (p + 1) (by omega))).f n ≫
      ((B.dualResolutionAdjacentQuotientIsoLayer p).hom.f n ≫
        (B.dualResolutionLayerTranslatedRowIso p).hom.f n) = _
  rw [← Category.assoc, ← HomologicalComplex.comp_f, dualResolutionAdjacentQuotientIsoLayer_π_hom]
  change ((total.map (B.resolutionSingleLayerToTail p) (.down ℤ)).f n).unop ≫
      (B.resolutionLayerTotalDegreeIso p n).inv.unop = _
  rw [← CategoryTheory.unop_comp, resolutionLayerTotalDegreeIso_inv,
    Category.assoc, ιTotal_map]
  simpa only [resolutionSingleLayerToTail, HomologicalComplex.singleToResolutionStupidTrunc_f_self,
    Category.assoc, Iso.inv_hom_id_assoc, dualResolutionTailDegreeProjection]

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

local notation "KF" => ((F.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj K
local notation "KG" => ((G.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj K

variable [KF.HasTotal (.down ℤ)] [KG.HasTotal (.down ℤ)]

/-- The original coefficient map on the unop horizontal row. -/
def rowMap (p : ℤ) : (KF.flip.X p).unop ⟶ (KG.flip.X p).unop :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map
    ((NatTrans.mapHomologicalComplex (NatTrans.op α) (.down ℤ)).app (K.flip.X p)).op

private def translatedRowMap (p : ℤ) :
    (KF.resolutionLayerTranslatedRow p).unop ⟶ (KG.resolutionLayerTranslatedRow p).unop :=
  restrictionMap (rowMap K α p) (ComplexShape.integerDownTranslateEmbedding p).op

private theorem quotientTranslated_naturality (p : ℤ) :
    layerMap K α p ≫ (quotientTranslatedIso KG p).hom =
      (quotientTranslatedIso KF p).hom ≫ translatedRowMap K α p := by
  apply (cancel_epi (cokernel.π (KF.dualResolutionTailMap p (p + 1) (by omega)))).1
  rw [← Category.assoc, layerMap_π, Category.assoc]
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Category.assoc, quotientTranslated_projection,
    quotientTranslated_projection_assoc]
  change (tailMap K α p).f n ≫ KG.dualResolutionTailDegreeProjection p (n - p) p n (by omega) =
    KF.dualResolutionTailDegreeProjection p (n - p) p n (by omega) ≫
      α.app (Opposite.unop ((K.X (n - p)).X p))
  exact tailMap_projection K α p (n - p) p n (by omega)

private theorem translatedHomology_naturality (p n : ℤ) :
    homologyMap (translatedRowMap K α p) n ≫
        (KG.dualResolutionTranslatedRowHomologyIso p n).hom =
      (KF.dualResolutionTranslatedRowHomologyIso p n).hom ≫ homologyMap (rowMap K α p) (n - p) := by
  exact restrictionCompare_naturality (rowMap K α p)
    (ComplexShape.integerDownTranslateEmbedding p).op
    (n - 1) n (n + 1) (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    rfl rfl rfl (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]; omega)

/-- The adjacent quotient-to-row comparison preserves the coefficient map and original degree. -/
@[reassoc]
theorem layerRowHomology_naturality (p n : ℤ) :
    homologyMap (layerMap K α p) n ≫
        homologyMap (KG.dualResolutionAdjacentQuotientIsoLayer p).hom n ≫
          (KG.dualResolutionLayerRowHomologyAtDegreeIso p n).hom =
      homologyMap (KF.dualResolutionAdjacentQuotientIsoLayer p).hom n ≫
        (KF.dualResolutionLayerRowHomologyAtDegreeIso p n).hom ≫
          homologyMap (rowMap K α p) (n - p) := by
  have h := congrArg (fun f => homologyMap f n) (quotientTranslated_naturality K α p)
  have h' := congrArg (fun f => f ≫ (KG.dualResolutionTranslatedRowHomologyIso p n).hom) h
  simp only [quotientTranslatedIso, Iso.trans_hom, homologyMap_comp, Category.assoc] at h'
  rw [translatedHomology_naturality K α p n] at h'
  simpa only [dualResolutionLayerRowHomologyAtDegreeIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc] using h'

end HomologicalComplex₂.ResolutionProductTailCoefficient
