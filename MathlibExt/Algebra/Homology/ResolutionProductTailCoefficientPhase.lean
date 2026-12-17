/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientRows

/-!
# Coefficient maps and the original first-page row phase

The original first-page term comparison is its physical layer comparison
followed by translated row homology and homology unop. Equality of the two
sum-degree labels is transported explicitly. The original integer phase
commutes with the coefficient row map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace HomologicalComplex₂.ResolutionProductTailCoefficient

variable {D : Type uD} [Category.{vD} D] [Abelian D]

private theorem cokernelMapIso_indices
    (B : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [B.HasTotal (.down ℤ)]
    {a b a' b' : ℤ} (h₁ : a ≤ b) (h₂ : a' ≤ b') (ha : a = a') (hb : b = b')
    (w : B.dualResolutionTailMap a b h₁ ≫ (eqToIso (congrArg B.dualResolutionTail ha)).hom =
      (eqToIso (congrArg B.dualResolutionTail hb)).hom ≫ B.dualResolutionTailMap a' b' h₂) :
    cokernel.mapIso (B.dualResolutionTailMap a b h₁) (B.dualResolutionTailMap a' b' h₂)
        (eqToIso (congrArg B.dualResolutionTail hb)) (eqToIso (congrArg B.dualResolutionTail ha)) w =
      B.dualResolutionTailQuotientIsoOfIndicesEq h₁ h₂ ha hb := by
  subst a' b'
  apply Iso.ext
  apply (cancel_epi (cokernel.π (B.dualResolutionTailMap a b h₁))).1
  simp only [dualResolutionTailQuotientIsoOfIndicesEq, eqToIso_refl, Iso.refl_hom,
    cokernel.mapIso_hom, cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]

private theorem literalLayerIso_eq
    (B : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [B.HasTotal (.down ℤ)] (p : ℤ) :
    B.dualResolutionLiteralCutoffIntervalIsoLayer p =
      B.dualResolutionTailIntervalComplexIso p (p + 1) (by omega) ≪≫
        B.dualResolutionAdjacentQuotientIsoLayer p := by
  have h := cokernelMapIso_indices B (a := -(-p)) (b := -(-(p + 1))) (a' := p) (b' := p + 1)
    (by omega) (by omega) (neg_neg p) (neg_neg (p + 1)) (by
      simpa only [dualResolutionTailNegCutIso, dualResolutionTailEIntFunctor,
        Functor.integerCoconeEIntExtension, dualResolutionTailFunctor] using
          B.dualResolutionTailNegCutIso_map p (p + 1) (by omega))
  simpa only [dualResolutionLiteralCutoffIntervalIsoLayer, dualResolutionTailIntervalComplexIso,
    dualResolutionTailNegCutIso, dualResolutionTailEIntFunctor,
    Functor.integerCoconeEIntExtension, dualResolutionTailFunctor] using
      congrArg (fun e => e ≪≫ B.dualResolutionAdjacentQuotientIsoLayer p) h.symm

open ResolutionProductTailCommonBoundary

/-- The original first-page term comparison is the physical adjacent-tail chart,
translated-row homology and native unop comparison, with its actual sum-degree transport. -/
theorem firstPageTermIso_eq
    (B : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [B.HasTotal (.down ℤ)] (p q : ℤ) :
    (B.dualResolutionTailE1TermIso p q).hom =
      (finiteStageFirstLayerIso B p q).hom ≫
        homologyMap (B.dualResolutionAdjacentQuotientIsoLayer p).hom (p + q) ≫
          (B.dualResolutionLayerRowHomologyAtDegreeIso p (p + q)).hom ≫
            (eqToIso (congrArg (fun i => (B.flip.X p).unop.homology i)
              (show p + q - p = q by omega))).hom ≫
                (B.dualResolutionRowHomologyTermIso p q).hom := by
  let θ (n : ℤ) (hn : n = CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological.deg (p, q))
      (hnq : n - p = q) :=
    (B.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
      CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological (p, q)
      ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt) (by congr 1; omega) rfl n hn).hom ≫
      homologyMap (B.dualResolutionLiteralCutoffIntervalIsoLayer p).hom n ≫
        (B.dualResolutionLayerRowHomologyAtDegreeIso p n).hom ≫
          (eqToIso (congrArg (fun i => (B.flip.X p).unop.homology i) hnq)).hom
  have hdegree {n m : ℤ}
      (hn : n = CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological.deg (p, q))
      (hm : m = CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological.deg (p, q))
      (hnq : n - p = q) (hmq : m - p = q) (h : n = m) : θ n hn hnq = θ m hm hmq := by
    subst m
    rfl
  calc
    _ = θ (q + p) (by omega) (by omega) ≫ (B.dualResolutionRowHomologyTermIso p q).hom := by
      simp only [θ, dualResolutionTailE1TermIso, dualResolutionTailE1LiteralSourceRowIso,
        dualResolutionLayerRowHomologyAtSumIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    _ = θ (p + q) rfl (by omega) ≫ (B.dualResolutionRowHomologyTermIso p q).hom := by
      exact congrArg (fun f => f ≫ (B.dualResolutionRowHomologyTermIso p q).hom)
        (hdegree (n := p + q) (m := q + p) rfl (by omega)
          (by omega) (by omega) (add_comm p q)).symm
    _ = _ := by
      simp only [θ, finiteStageFirstLayerIso_eq_original,
        dualResolutionTailSpectralSequenceE1PhysicalIso, literalLayerIso_eq,
        Iso.trans_hom, Functor.mapIso_hom, homologyMap_comp, Category.assoc]

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

local notation "KF" => ((F.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj K
local notation "KG" => ((G.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj K

/-- The original coefficient map of horizontal homology complexes, before phase untwisting. -/
def horizontalHomologyMap (q : ℤ) : KF.dualResolutionHorizontalHomologyComplex q ⟶
    KG.dualResolutionHorizontalHomologyComplex q :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (verticalHomologyComplexMapOfShapes
      ((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map (bicomplexMap K α)) q).op

variable [KF.HasTotal (.down ℤ)] [KG.HasTotal (.down ℤ)]

@[reassoc]
private theorem rowTerm_naturality (p q : ℤ) :
    homologyMap (rowMap K α p) q ≫ (KG.dualResolutionRowHomologyTermIso p q).hom =
      (KF.dualResolutionRowHomologyTermIso p q).hom ≫ (horizontalHomologyMap K α q).f p := by
  have h := congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality (rowMap K α p) q)
  simpa only [dualResolutionRowHomologyTermIso, HomologicalComplex.homologyUnop,
    horizontalHomologyMap, rowMap, dualResolutionHorizontalHomologyComplex,
    CategoryTheory.unop_comp, HomologicalComplex.op_unop, Opposite.unop_op] using h.symm

@[reassoc]
private theorem homologyIndex_naturality {X Y : CochainComplex D ℤ} (f : X ⟶ Y)
    {i j : ℤ} (h : i = j) :
    homologyMap f i ≫ (eqToIso (congrArg Y.homology h)).hom =
      (eqToIso (congrArg X.homology h)).hom ≫ homologyMap f j := by
  subst j
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- The actual native first-page term map preserves the original signed row term comparison. -/
@[reassoc]
theorem firstPageTerm_naturality (p q : ℤ) :
    ((spectralSequenceMap K α).hom 1 le_rfl).f (p, q) ≫ (KG.dualResolutionTailE1TermIso p q).hom =
      (KF.dualResolutionTailE1TermIso p q).hom ≫ (horizontalHomologyMap K α q).f p := by
  rw [firstPageTermIso_eq, firstPageTermIso_eq]
  simp only [Category.assoc]
  rw [firstPage_naturality_assoc K α p q, layerRowHomology_naturality_assoc K α p (p + q),
    homologyIndex_naturality_assoc (rowMap K α p) (show p + q - p = q by omega),
    rowTerm_naturality K α p q]

private def signedMap (q : ℤ) : KF.dualResolutionSignedHorizontalHomologyComplex q ⟶
    KG.dualResolutionSignedHorizontalHomologyComplex q where
  f p := (horizontalHomologyMap K α q).f p
  comm' p p' _ := by
    change (horizontalHomologyMap K α q).f p ≫
        (q.negOnePow • (KG.dualResolutionHorizontalHomologyComplex q).d p p') =
      (q.negOnePow • (KF.dualResolutionHorizontalHomologyComplex q).d p p') ≫
        (horizontalHomologyMap K α q).f p'
    rw [Linear.comp_units_smul, Linear.units_smul_comp, (horizontalHomologyMap K α q).comm p p']

private theorem phase_naturality (q : ℤ) :
    signedMap K α q ≫ ((KG.dualResolutionHorizontalHomologyComplex q).verticalIntegerSignTwistIso q).hom =
      ((KF.dualResolutionHorizontalHomologyComplex q).verticalIntegerSignTwistIso q).hom ≫
        horizontalHomologyMap K α q := by
  apply HomologicalComplex.hom_ext
  intro p
  change (horizontalHomologyMap K α q).f p ≫ ((p * q).negOnePow • 𝟙 _) =
    ((p * q).negOnePow • 𝟙 _) ≫ (horizontalHomologyMap K α q).f p
  rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp]

private theorem firstPageRowIso_naturality (q : ℤ) :
    CategoryTheory.SpectralSequence.firstPageRowMap ((spectralSequenceMap K α).hom 1 le_rfl) q ≫
        (KG.dualResolutionTailFirstPageRowIso q).hom =
      (KF.dualResolutionTailFirstPageRowIso q).hom ≫ signedMap K α q := by
  apply HomologicalComplex.hom_ext
  intro p
  exact firstPageTerm_naturality K α p q

/-- The same native first-page row map commutes with the original integer phase untwisting. -/
@[reassoc]
theorem firstPageUntwistedIso_naturality (q : ℤ) :
    CategoryTheory.SpectralSequence.firstPageRowMap ((spectralSequenceMap K α).hom 1 le_rfl) q ≫
        (KG.dualResolutionTailFirstPageRowUntwistedIso q).hom =
      (KF.dualResolutionTailFirstPageRowUntwistedIso q).hom ≫ horizontalHomologyMap K α q := by
  dsimp only [dualResolutionTailFirstPageRowUntwistedIso, Iso.trans_hom]
  rw [← Category.assoc, firstPageRowIso_naturality K α q, Category.assoc,
    phase_naturality K α q, ← Category.assoc]

/-- Native homology of an actual complex map preserves its original three-term
short-complex comparison at the given predecessor, center and successor. -/
theorem homologyScCompare_naturality {I : Type*} {c : ComplexShape I}
    {X Y : HomologicalComplex D c} (f : X ⟶ Y)
    (i j k : I) (hi : c.prev j = i) (hk : c.next j = k) :
    homologyMap f j ≫ (Y.homologyIsoSc' i j k hi hk).hom =
      (X.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((shortComplexFunctor' D c i j k).map f) := by
  subst i k
  simpa only [homologyIsoSc'_eq_refl, Iso.refl_hom, Category.comp_id, Category.id_comp] using
    (rfl : homologyMap f j = homologyMap f j)

private theorem secondPageSigned_naturality (p q : ℤ) :
    ((spectralSequenceMap K α).hom 2 (by omega)).f (p, q) ≫
        (KG.dualResolutionTailE2SignedHomologyIso p q).hom =
      (KF.dualResolutionTailE2SignedHomologyIso p q).hom ≫ homologyMap (signedMap K α q) p := by
  let φ := (spectralSequenceMap K α).hom 1 le_rfl
  let ψ := (shortComplexFunctor' D (.up' ((1, 0) : ℤ × ℤ))
    (p - 1, q) (p, q) (p + 1, q)).map φ
  let χ := (shortComplexFunctor' D (.up ℤ) (p - 1) p (p + 1)).map (signedMap K α q)
  have hSC : ψ ≫ (KG.dualResolutionTailE1ShortComplexIso p q).hom =
      (KF.dualResolutionTailE1ShortComplexIso p q).hom ≫ χ := by
    apply ShortComplex.Hom.ext
    · exact firstPageTerm_naturality K α (p - 1) q
    · exact firstPageTerm_naturality K α p q
    · exact firstPageTerm_naturality K α (p + 1) q
  have hH := congrArg (fun f => ShortComplex.homologyMap f) hSC
  simp only [ShortComplex.homologyMap_comp] at hH
  have h₁ := homologyScCompare_naturality φ (p - 1, q) (p, q) (p + 1, q)
    ((ComplexShape.up' ((1, 0) : ℤ × ℤ)).prev_eq' (by ext <;> simp))
    ((ComplexShape.up' ((1, 0) : ℤ × ℤ)).next_eq' (by ext <;> simp))
  let eF := (KF.dualResolutionSignedHorizontalHomologyComplex q).homologyIsoSc'
    (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
  let eG := (KG.dualResolutionSignedHorizontalHomologyComplex q).homologyIsoSc'
    (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
  have h₂ : ShortComplex.homologyMap χ ≫ eG.inv =
      eF.inv ≫ homologyMap (signedMap K α q) p := by
    have h := homologyScCompare_naturality (signedMap K α q)
      (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)
    apply (cancel_mono eG.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hpage : ((spectralSequenceMap K α).hom 2 (by omega)).f (p, q) ≫
      (KG.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).inv =
    (KF.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).inv ≫ homologyMap φ (p, q) := by
    apply (cancel_mono (KG.dualResolutionTailSpectralSequence.iso 1 2 (p, q) rfl le_rfl).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [(spectralSequenceMap K α).comm 1 2 (p, q) rfl le_rfl,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  dsimp only [dualResolutionTailE2SignedHomologyIso, Iso.trans_hom, Iso.symm_hom,
    ShortComplex.homologyMapIso_hom]
  simp only [Category.assoc]
  rw [reassoc_of% hpage, reassoc_of% h₁, reassoc_of% hH, reassoc_of% h₂]

/-- The actual native second-page map preserves the original phase-normalized homology row. -/
@[reassoc]
theorem secondPageHomologyResolution_naturality (p q : ℤ) :
    ((spectralSequenceMap K α).hom 2 (by omega)).f (p, q) ≫
        (KG.dualResolutionTailE2HomologyResolutionIso p q).hom =
      (KF.dualResolutionTailE2HomologyResolutionIso p q).hom ≫
        homologyMap (horizontalHomologyMap K α q) p := by
  have h := congrArg (fun f => homologyMap f p) (phase_naturality K α q)
  simp only [homologyMap_comp] at h
  dsimp only [dualResolutionTailE2HomologyResolutionIso, Iso.trans_hom,
    CochainComplex.verticalIntegerSignTwistHomologyIso, Functor.mapIso_hom]
  rw [← Category.assoc, secondPageSigned_naturality K α p q, Category.assoc, h, ← Category.assoc]

end HomologicalComplex₂.ResolutionProductTailCoefficient
