/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailComplexSpectralMaps
public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientPhase

/-!
# Actual complex lifts preserve the native first-page phase

The original adjacent-tail quotient projection identifies its translated
row map with the actual flipped bicomplex map. Existing generic restriction
and term-coordinate comparisons then give the native signed row square.
The actual sequence successor square computes the same phase-normalized
second-page homology map, without an expected page-map premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace HomologicalComplex₂.ResolutionProductTailComplexMorphism

open ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)] (w : K ⟶ L)

local notation "τ" => (fun a : ℤ => dualResolutionTailHom w a)
local notation "hc" => (fun (a b : ℤ) (h : a ≤ b) => (dualResolutionTailHom_cutoff w h).symm)

/-- The actual flipped lift maps the original unop horizontal row. -/
def rowComplexMap (p : ℤ) : (L.flip.X p).unop ⟶ (K.flip.X p).unop :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map w).f p).op

private def translatedComplexMap (p : ℤ) : (L.resolutionLayerTranslatedRow p).unop ⟶
    (K.resolutionLayerTranslatedRow p).unop :=
  restrictionMap (rowComplexMap w p) (ComplexShape.integerDownTranslateEmbedding p).op

private theorem quotientTranslated_complexMap (p : ℤ) : layerCoefficient τ hc p ≫
      (ResolutionProductTailCoefficient.quotientTranslatedIso K p).hom =
    (ResolutionProductTailCoefficient.quotientTranslatedIso L p).hom ≫
      translatedComplexMap w p := by
  apply (cancel_epi (cokernel.π (L.dualResolutionTailMap p (p + 1) (by omega)))).1
  rw [← Category.assoc, layerCoefficient_π, Category.assoc]
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Category.assoc,
    ResolutionProductTailCoefficient.quotientTranslated_projection,
    ResolutionProductTailCoefficient.quotientTranslated_projection_assoc]
  change (τ p).f n ≫ K.dualResolutionTailDegreeProjection p (n - p) p n (by omega) =
    L.dualResolutionTailDegreeProjection p (n - p) p n (by omega) ≫ ((w.f (n - p)).f p).unop
  exact dualResolutionTailHom_projection w p (n - p) p n (by omega)

private theorem translatedHomology_complexMap (p n : ℤ) :
    homologyMap (translatedComplexMap w p) n ≫ (K.dualResolutionTranslatedRowHomologyIso p n).hom =
      (L.dualResolutionTranslatedRowHomologyIso p n).hom ≫
        homologyMap (rowComplexMap w p) (n - p) :=
  ResolutionProductTailCoefficient.restrictionCompare_naturality (rowComplexMap w p)
    (ComplexShape.integerDownTranslateEmbedding p).op
    (n - 1) n (n + 1) (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    rfl rfl rfl (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]; omega)

@[reassoc]
private theorem layerRow_complexMap (p n : ℤ) : homologyMap (layerCoefficient τ hc p) n ≫
      homologyMap (K.dualResolutionAdjacentQuotientIsoLayer p).hom n ≫
        (K.dualResolutionLayerRowHomologyAtDegreeIso p n).hom =
    homologyMap (L.dualResolutionAdjacentQuotientIsoLayer p).hom n ≫
      (L.dualResolutionLayerRowHomologyAtDegreeIso p n).hom ≫
        homologyMap (rowComplexMap w p) (n - p) := by
  have h := congrArg (fun f => homologyMap f n) (quotientTranslated_complexMap w p)
  have h' := congrArg (fun f => f ≫ (K.dualResolutionTranslatedRowHomologyIso p n).hom) h
  simp only [ResolutionProductTailCoefficient.quotientTranslatedIso, Iso.trans_hom,
    homologyMap_comp, Category.assoc] at h'
  rw [translatedHomology_complexMap w p n] at h'
  simpa only [dualResolutionLayerRowHomologyAtDegreeIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc] using h'

/-- The native unop of the actual homology-complex map retains every resolution degree. -/
def horizontalComplexMap (q : ℤ) : L.dualResolutionHorizontalHomologyComplex q ⟶
    K.dualResolutionHorizontalHomologyComplex q :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (verticalHomologyComplexMapOfShapes
      ((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map w) q).op

private theorem rowTerm_complexMap (p q : ℤ) :
    homologyMap (rowComplexMap w p) q ≫ (K.dualResolutionRowHomologyTermIso p q).hom =
      (L.dualResolutionRowHomologyTermIso p q).hom ≫ (horizontalComplexMap w q).f p := by
  have h := congrArg Quiver.Hom.unop
    (HomologicalComplex.homologyOp_hom_naturality (rowComplexMap w p) q)
  simpa only [dualResolutionRowHomologyTermIso, HomologicalComplex.homologyUnop,
    horizontalComplexMap, rowComplexMap, dualResolutionHorizontalHomologyComplex,
    CategoryTheory.unop_comp, HomologicalComplex.op_unop, Opposite.unop_op] using h.symm

@[reassoc]
private theorem homologyIndex_complexMap {X Y : CochainComplex D ℤ} (f : X ⟶ Y)
    {i j : ℤ} (h : i = j) : homologyMap f i ≫ (eqToIso (congrArg Y.homology h)).hom =
      (eqToIso (congrArg X.homology h)).hom ≫ homologyMap f j := by
  subst j
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- The actual native first-page lift preserves the original signed term comparison. -/
@[reassoc]
theorem firstPageTerm_complexMap (p q : ℤ) :
    ((spectralSequenceHom w).hom 1 le_rfl).f (p, q) ≫ (K.dualResolutionTailE1TermIso p q).hom =
      (L.dualResolutionTailE1TermIso p q).hom ≫ (horizontalComplexMap w q).f p := by
  rw [ResolutionProductTailCoefficient.firstPageTermIso_eq,
    ResolutionProductTailCoefficient.firstPageTermIso_eq]
  simp only [Category.assoc]
  rw [firstPageHom_naturality_assoc w p q, layerRow_complexMap_assoc w p (p + q),
    homologyIndex_complexMap_assoc (rowComplexMap w p) (show p + q - p = q by omega),
    rowTerm_complexMap w p q]

private def signedComplexMap (q : ℤ) : L.dualResolutionSignedHorizontalHomologyComplex q ⟶
    K.dualResolutionSignedHorizontalHomologyComplex q where
  f p := (horizontalComplexMap w q).f p
  comm' p p' _ := by
    change (horizontalComplexMap w q).f p ≫
        (q.negOnePow • (K.dualResolutionHorizontalHomologyComplex q).d p p') =
      (q.negOnePow • (L.dualResolutionHorizontalHomologyComplex q).d p p') ≫
        (horizontalComplexMap w q).f p'
    rw [Linear.comp_units_smul, Linear.units_smul_comp, (horizontalComplexMap w q).comm p p']

private theorem phase_complexMap (q : ℤ) : signedComplexMap w q ≫
      ((K.dualResolutionHorizontalHomologyComplex q).verticalIntegerSignTwistIso q).hom =
    ((L.dualResolutionHorizontalHomologyComplex q).verticalIntegerSignTwistIso q).hom ≫
      horizontalComplexMap w q := by
  apply HomologicalComplex.hom_ext
  intro p
  change (horizontalComplexMap w q).f p ≫ ((p * q).negOnePow • 𝟙 _) =
    ((p * q).negOnePow • 𝟙 _) ≫ (horizontalComplexMap w q).f p
  rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp]

private theorem secondPageSigned_complexMap (p q : ℤ) :
    ((spectralSequenceHom w).hom 2 (by omega)).f (p, q) ≫
        (K.dualResolutionTailE2SignedHomologyIso p q).hom =
      (L.dualResolutionTailE2SignedHomologyIso p q).hom ≫ homologyMap (signedComplexMap w q) p := by
  let φ := (spectralSequenceHom w).hom 1 le_rfl
  let ψ := (shortComplexFunctor' D (.up' ((1, 0) : ℤ × ℤ))
    (p - 1, q) (p, q) (p + 1, q)).map φ
  let χ := (shortComplexFunctor' D (.up ℤ) (p - 1) p (p + 1)).map (signedComplexMap w q)
  have hSC : ψ ≫ (K.dualResolutionTailE1ShortComplexIso p q).hom =
      (L.dualResolutionTailE1ShortComplexIso p q).hom ≫ χ := by
    apply ShortComplex.Hom.ext
    · exact firstPageTerm_complexMap w (p - 1) q
    · exact firstPageTerm_complexMap w p q
    · exact firstPageTerm_complexMap w (p + 1) q
  have hH := congrArg (fun f => ShortComplex.homologyMap f) hSC
  simp only [ShortComplex.homologyMap_comp] at hH
  have h₁ := ResolutionProductTailCoefficient.homologyScCompare_naturality φ
    (p - 1, q) (p, q) (p + 1, q)
    ((ComplexShape.up' ((1, 0) : ℤ × ℤ)).prev_eq' (by ext <;> simp))
    ((ComplexShape.up' ((1, 0) : ℤ × ℤ)).next_eq' (by ext <;> simp))
  let eL := (L.dualResolutionSignedHorizontalHomologyComplex q).homologyIsoSc'
    (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
  let eK := (K.dualResolutionSignedHorizontalHomologyComplex q).homologyIsoSc'
    (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
  have h₂ : ShortComplex.homologyMap χ ≫ eK.inv =
      eL.inv ≫ homologyMap (signedComplexMap w q) p := by
    have h := ResolutionProductTailCoefficient.homologyScCompare_naturality (signedComplexMap w q)
      (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
    apply (cancel_mono eK.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hpage : ((spectralSequenceHom w).hom 2 (by omega)).f (p, q) ≫
      (K.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).inv =
    (L.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).inv ≫
      homologyMap φ (p, q) := by
    apply (cancel_mono (K.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [(spectralSequenceHom w).comm 1 2 (p, q) rfl le_rfl,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  dsimp only [dualResolutionTailE2SignedHomologyIso, Iso.trans_hom, Iso.symm_hom,
    ShortComplex.homologyMapIso_hom]
  simp only [Category.assoc]
  rw [reassoc_of% hpage, reassoc_of% h₁, reassoc_of% hH, reassoc_of% h₂]

/-- The actual native second-page map preserves the original phase-normalized homology row. -/
@[reassoc]
theorem secondPageHomologyResolution_complexMap (p q : ℤ) :
    ((spectralSequenceHom w).hom 2 (by omega)).f (p, q) ≫
        (K.dualResolutionTailE2HomologyResolutionIso p q).hom =
      (L.dualResolutionTailE2HomologyResolutionIso p q).hom ≫
        homologyMap (horizontalComplexMap w q) p := by
  have h := congrArg (fun f => homologyMap f p) (phase_complexMap w q)
  simp only [homologyMap_comp] at h
  dsimp only [dualResolutionTailE2HomologyResolutionIso, Iso.trans_hom,
    CochainComplex.verticalIntegerSignTwistHomologyIso, Functor.mapIso_hom]
  rw [← Category.assoc, secondPageSigned_complexMap w p q, Category.assoc, h, ← Category.assoc]

end HomologicalComplex₂.ResolutionProductTailComplexMorphism
