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

public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstPage
public import MathlibExt.Algebra.Homology.SpectralObject.BoundaryProjection
public import MathlibExt.CategoryTheory.Abelian.ZeroTriangleCokernelSequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import MathlibExt.Algebra.Homology.HomologySequenceDegreewiseSection
public import MathlibExt.Algebra.Homology.ResolutionProductLayerBoundaryMatrix
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import MathlibExt.Algebra.Homology.IntegerVerticalSignTwist

/-!
# The native first differential of the actual product tails

The same native spectral sequence computes its first differential from the
connecting map of three actual adjacent intervals. Both page comparisons
retain explicit integer endpoints and cohomological degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The source page comparison with the original adjacent interval. -/
abbrev dualResolutionTailE1SourceIso (p q : ℤ) :=
  K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p, q)
    ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl

/-- The target comparison uses the actual common endpoint of the two
adjacent intervals and the actual next cohomological degree. -/
abbrev dualResolutionTailE1TargetIso (p q : ℤ) :=
  K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p + 1, q)
    ((-p - 2 : ℤ) : EInt) ((-p - 1 : ℤ) : EInt)
    (by congr 1; omega) (by congr 1; omega) (p + q + 1) (by omega)

/-- The first differential is the actual native connecting map of the
three adjacent intervals, in the same original spectral object. -/
theorem dualResolutionTailE1_d_eq_nativeBoundary (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).d (p, q) (p + 1, q) =
      (K.dualResolutionTailE1SourceIso p q).hom ≫
        K.dualResolutionTailSpectralObject.δ
          (homOfLE (show ((-p - 2 : ℤ) : EInt) ≤ ((-p - 1 : ℤ) : EInt) by simp))
          (homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
          (p + q) (p + q + 1) rfl ≫
        (K.dualResolutionTailE1TargetIso p q).inv := by
  have hpq : (ComplexShape.up' ((1, 0) : ℤ × ℤ)).Rel (p, q) (p + 1, q) := by
    change (p, q) + (1, 0) = (p + 1, q)
    ext <;> simp
  exact K.dualResolutionTailSpectralObject.spectralSequence_first_page_d_eq
    coreE₁DecreasingCohomological (p, q) (p + 1, q) hpq
    ((-p - 2 : ℤ) : EInt) ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt)
    (by congr 1; omega) rfl rfl (p + q) (p + q + 1) rfl rfl

/-- The adjacent-interval boundary is the original zero-endpoint tail
boundary followed by the actual projection to the next layer interval. -/
theorem dualResolutionTail_boundary_from_zeroEndpoint (p q : ℤ) :
    K.dualResolutionTailSpectralObject.δ
        (homOfLE (show (⊥ : EInt) ≤ ((-p - 2 : ℤ) : EInt) from bot_le) ≫
          homOfLE (show ((-p - 2 : ℤ) : EInt) ≤ ((-p - 1 : ℤ) : EInt) by simp))
        (homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
        (p + q) (p + q + 1) rfl ≫
      (K.dualResolutionTailSpectralObject.H (p + q + 1)).map
        (boundaryTargetProjection
          (homOfLE (show (⊥ : EInt) ≤ ((-p - 2 : ℤ) : EInt) from bot_le))
          (homOfLE (show ((-p - 2 : ℤ) : EInt) ≤ ((-p - 1 : ℤ) : EInt) by simp))) =
    K.dualResolutionTailSpectralObject.δ
      (homOfLE (show ((-p - 2 : ℤ) : EInt) ≤ ((-p - 1 : ℤ) : EInt) by simp))
      (homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
      (p + q) (p + q + 1) rfl :=
  K.dualResolutionTailSpectralObject.δ_comp_boundaryTargetProjection _ _ _ _ _ rfl

/-- The actual zero-endpoint tail quotient sequence is the derived layer
sequence, through the original cokernel universal properties. -/
def dualResolutionZeroEndpointLayerSequenceIso (p : ℤ) :
    CategoryTheory.Abelian.cokernelTriangleSequence
      (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail (p + 1))
      (K.dualResolutionTailMap p (p + 1) (by omega))
      (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail p)
      (zero_comp _) ≅
        (K.resolutionLayerTotalShortComplex p).unopComplexes :=
  CategoryTheory.Abelian.zeroTriangleCokernelSequenceIso _ ≪≫
    ((K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.isoCokernelSequence).symm

/-- The third map in the actual zero-endpoint sequence iso is the same
actual adjacent quotient-to-layer comparison. -/
theorem dualResolutionZeroEndpointLayerSequenceIso_hom_τ₃ (p : ℤ) :
    (K.dualResolutionZeroEndpointLayerSequenceIso p).hom.τ₃ =
      (K.dualResolutionAdjacentQuotientIsoLayer p).hom := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega)))).1
  rw [dualResolutionAdjacentQuotientIsoLayer_π_hom]
  let S := (K.resolutionLayerTotalShortComplex p).unopComplexes
  let hS := (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes
  change cokernel.π S.f ≫ (hS.isoCokernelSequence).inv.τ₃ = S.g
  have h := (hS.isoCokernelSequence).inv.comm₂₃
  simpa only [Category.comp_id, Iso.refl_hom] using h.symm

/-- The first map in the actual zero-endpoint sequence iso is the
original native zero-cokernel comparison into the original tail. -/
theorem dualResolutionZeroEndpointLayerSequenceIso_hom_τ₁ (p : ℤ) :
    (K.dualResolutionZeroEndpointLayerSequenceIso p).hom.τ₁ =
      (cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ))
          (Y := K.dualResolutionTail (p + 1))).hom := by
  dsimp only [dualResolutionZeroEndpointLayerSequenceIso, Iso.trans_hom,
    CategoryTheory.Abelian.zeroTriangleCokernelSequenceIso,
    CategoryTheory.ShortComplex.ShortExact.isoCokernelSequence]
  simp only [Category.comp_id, Iso.refl_hom]

/-- The zero-endpoint boundary retains the native sign after transport
to the actual chosen layer sequence. -/
@[reassoc]
theorem dualResolutionZeroEndpointBoundary_naturality (p n : ℤ) :
    (CategoryTheory.Abelian.cokernelTriangleSequence_shortExact
        (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail (p + 1))
        (K.dualResolutionTailMap p (p + 1) (by omega))
        (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail p)
        (zero_comp _)).δ n (n + 1) (by change n + 1 = n + 1; rfl) ≫
      HomologicalComplex.homologyMap
        (K.dualResolutionZeroEndpointLayerSequenceIso p).hom.τ₁ (n + 1) =
    HomologicalComplex.homologyMap
        (K.dualResolutionZeroEndpointLayerSequenceIso p).hom.τ₃ n ≫
      (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.δ n (n + 1)
        (by change n + 1 = n + 1; rfl) :=
  HomologicalComplex.HomologySequence.δ_naturality
    (K.dualResolutionZeroEndpointLayerSequenceIso p).hom
    (CategoryTheory.Abelian.cokernelTriangleSequence_shortExact _ _ _ _)
    (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes n (n + 1)
    (by change n + 1 = n + 1; rfl)

/-- The actual zero-endpoint quotient boundary is the actual layer
boundary after its computed source and target cokernel comparisons. -/
theorem dualResolutionZeroEndpointBoundary_layerSquare (p n : ℤ) :
    (CategoryTheory.Abelian.cokernelTriangleSequence_shortExact
        (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail (p + 1))
        (K.dualResolutionTailMap p (p + 1) (by omega))
        (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail p)
        (zero_comp _)).δ n (n + 1) (by change n + 1 = n + 1; rfl) ≫
      HomologicalComplex.homologyMap
        (cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ))
          (Y := K.dualResolutionTail (p + 1))).hom (n + 1) =
    HomologicalComplex.homologyMap (K.dualResolutionAdjacentQuotientIsoLayer p).hom n ≫
      (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.δ n (n + 1)
        (by change n + 1 = n + 1; rfl) := by
  simpa only [dualResolutionZeroEndpointLayerSequenceIso_hom_τ₁,
    dualResolutionZeroEndpointLayerSequenceIso_hom_τ₃] using
      K.dualResolutionZeroEndpointBoundary_naturality p n

/-- The actual dual degreewise splitting of the chosen tail-to-layer
sequence. It is derived from the original diagonal component splittings. -/
def dualResolutionLayerDegreewiseSplitting (p n : ℤ) :
    ((K.resolutionLayerTotalShortComplex p).unopComplexes.map
      (HomologicalComplex.eval D (ComplexShape.up ℤ) n)).Splitting := by
  letI := K.hasTotal_resolutionSingleLayer p
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail (p + 1)
  exact (totalComponentSplitting (ComplexShape.down ℤ)
    (K.resolutionSingleLayerToTail p) (K.resolutionTailMap p (p + 1) (by omega))
    (K.resolutionSingleLayerToTail_comp_nextCut p) (K.resolutionLayerComponentSplitting p) n).unop

/-- The actual product-tail projection onto its original single layer. -/
def dualResolutionTailToSingleLayer (p : ℤ) :
    K.dualResolutionTail p ⟶ K.dualResolutionLayerComplex p := by
  letI := K.hasTotal_resolutionSingleLayer p
  letI := K.hasTotal_resolutionTail p
  exact (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (total.map (K.resolutionSingleLayerToTail p) (ComplexShape.down ℤ)).op

/-- The actual quotient map from the zero interval to the next layer
retains the original tail projection through both cokernel universal properties. -/
theorem dualResolutionZeroToLayer_cokernelMap (p : ℤ) :
    cokernel.map
        (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail (p + 1))
        (K.dualResolutionTailMap (p + 1) (p + 2) (by omega))
        (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail (p + 2))
        (𝟙 _) (by rw [zero_comp, comp_zero]) ≫
      (K.dualResolutionAdjacentQuotientIsoLayer (p + 1)).hom =
    (cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ))
          (Y := K.dualResolutionTail (p + 1))).hom ≫
      K.dualResolutionTailToSingleLayer (p + 1) := by
  apply (cancel_epi (cokernel.π
    (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail (p + 1)))).1
  simp only [cokernel.map, cokernel.π_desc_assoc, Category.id_comp]
  rw [dualResolutionAdjacentQuotientIsoLayer_π_hom,
    ← Category.assoc, cokernelZeroIsoTarget_hom, cokernel.π_desc, Category.id_comp]
  rfl

/-- Native homology of the actual zero-to-layer quotient map preserves
the original tail projection and both computed cokernel comparisons. -/
theorem dualResolutionZeroToLayer_homologyMap (p n : ℤ) :
    HomologicalComplex.homologyMap
        (cokernel.map
          (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail (p + 1))
          (K.dualResolutionTailMap (p + 1) (p + 2) (by omega))
          (0 : (0 : CochainComplex D ℤ) ⟶ K.dualResolutionTail (p + 2))
          (𝟙 _) (by rw [zero_comp, comp_zero])) n ≫
      HomologicalComplex.homologyMap (K.dualResolutionAdjacentQuotientIsoLayer (p + 1)).hom n =
    HomologicalComplex.homologyMap
        (cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ))
          (Y := K.dualResolutionTail (p + 1))).hom n ≫
      HomologicalComplex.homologyMap (K.dualResolutionTailToSingleLayer (p + 1)) n := by
  rw [← HomologicalComplex.homologyMap_comp, dualResolutionZeroToLayer_cokernelMap,
    HomologicalComplex.homologyMap_comp]

/-- The literal-cutoff adjacent boundary is the original tail boundary
projected to the next layer, through the actual quotient comparisons. -/
theorem dualResolutionLiteralBoundary_layerSquare (p n : ℤ) :
    K.dualResolutionTailSpectralObject.δ
        (homOfLE (show ((-(p + 2) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
        n (n + 1) rfl ≫
      HomologicalComplex.homologyMap (K.dualResolutionLiteralCutoffIntervalIsoLayer (p + 1)).hom
        (n + 1) =
    HomologicalComplex.homologyMap (K.dualResolutionLiteralCutoffIntervalIsoLayer p).hom n ≫
      (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.δ n (n + 1)
        (by change n + 1 = n + 1; rfl) ≫
      HomologicalComplex.homologyMap (K.dualResolutionTailToSingleLayer (p + 1)) (n + 1) := by
  let X := K.dualResolutionTailSpectralObject
  let u := homOfLE (show (⊥ : EInt) ≤ ((-(p + 2) : ℤ) : EInt) from bot_le)
  let f := homOfLE (show ((-(p + 2) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp)
  let g := homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  have hδ := X.δ_comp_boundaryTargetProjection u f g n (n + 1) rfl
  rw [← hδ, Category.assoc]
  have hp := K.dualResolutionZeroToLayer_homologyMap p (n + 1)
  have hs := K.dualResolutionZeroEndpointBoundary_layerSquare p n
  dsimp only [dualResolutionTailSpectralObject, CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagram,
    CategoryTheory.Abelian.SpectralObject.intervalQuotientFunctor,
    CategoryTheory.Abelian.SpectralObject.boundaryTargetProjection,
    dualResolutionLiteralCutoffIntervalIsoLayer,
    dualResolutionTailQuotientIsoOfIndicesEq] at hp hs ⊢
  simp only [Functor.map_comp, Functor.map_id, Category.id_comp, Category.comp_id,
    Opposite.op_unop, neg_neg] at hp hs ⊢
  rw [hp, ← Category.assoc, hs, Category.assoc]

/-- The native tail boundary is computed from the actual dual degreewise
section and retraction, with no supplied boundary comparison. -/
@[reassoc]
theorem dualResolutionLayerBoundary_cycleFormula (p n : ℤ) :
    (K.dualResolutionLayerComplex p).homologyπ n ≫
        (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.δ n (n + 1)
          (by change n + 1 = n + 1; rfl) =
      HomologicalComplex.sectionBoundaryCycleLift
          ((K.resolutionLayerTotalShortComplex p).unopComplexes)
          (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes n (n + 1)
          (K.dualResolutionLayerDegreewiseSplitting p n)
          (K.dualResolutionLayerDegreewiseSplitting p (n + 1)) ≫
        (K.dualResolutionTail (p + 1)).homologyπ (n + 1) :=
  HomologicalComplex.homologyπ_δ_eq_sectionBoundaryCycleLift
    ((K.resolutionLayerTotalShortComplex p).unopComplexes)
    (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes n (n + 1)
    (by change n + 1 = n + 1; rfl)
    (K.dualResolutionLayerDegreewiseSplitting p n)
    (K.dualResolutionLayerDegreewiseSplitting p (n + 1))

/-- Projection of the actual tail boundary to its next single layer
retains the original cycle-lift and native homology map. -/
@[reassoc]
theorem dualResolutionLayerBoundary_projectedCycleFormula (p n : ℤ) :
    (K.dualResolutionLayerComplex p).homologyπ n ≫
        (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.δ n (n + 1)
          (by change n + 1 = n + 1; rfl) ≫
        HomologicalComplex.homologyMap (K.dualResolutionTailToSingleLayer (p + 1)) (n + 1) =
      HomologicalComplex.sectionBoundaryCycleLift
          ((K.resolutionLayerTotalShortComplex p).unopComplexes)
          (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes n (n + 1)
          (K.dualResolutionLayerDegreewiseSplitting p n)
          (K.dualResolutionLayerDegreewiseSplitting p (n + 1)) ≫
        HomologicalComplex.cyclesMap (K.dualResolutionTailToSingleLayer (p + 1)) (n + 1) ≫
        (K.dualResolutionLayerComplex (p + 1)).homologyπ (n + 1) :=
  HomologicalComplex.homologyπ_δ_comp_homologyMap_eq_sectionBoundaryCycleLift
    ((K.resolutionLayerTotalShortComplex p).unopComplexes)
    (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes n (n + 1)
    (by change n + 1 = n + 1; rfl)
    (K.dualResolutionLayerDegreewiseSplitting p n)
    (K.dualResolutionLayerDegreewiseSplitting p (n + 1))
    (K.dualResolutionTailToSingleLayer (p + 1))

/-- In the original sum coordinates, the actual projected boundary
representative is exactly the unop of the actual signed layer matrix. -/
theorem dualResolutionLayerBoundary_projectedRepresentative (p q : ℤ) :
    HomologicalComplex.sectionBoundaryRepresentative
        ((K.resolutionLayerTotalShortComplex p).unopComplexes) (q + p) (q + (p + 1))
        (K.dualResolutionLayerDegreewiseSplitting p (q + p))
        (K.dualResolutionLayerDegreewiseSplitting p (q + (p + 1))) ≫
      (K.dualResolutionTailToSingleLayer (p + 1)).f (q + (p + 1)) =
    (K.dualResolutionLayerComplex p).iCycles (q + p) ≫
      (K.resolutionLayerBoundaryMatrix p q).unop := by
  letI := K.hasTotal_resolutionSingleLayer p
  letI := K.hasTotal_resolutionSingleLayer (p + 1)
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail (p + 1)
  dsimp only [HomologicalComplex.sectionBoundaryRepresentative,
    HomologicalComplex.sectionBoundaryLift, dualResolutionLayerDegreewiseSplitting,
    CategoryTheory.ShortComplex.Splitting.unop, dualResolutionTailToSingleLayer,
    resolutionLayerBoundaryMatrix, totalComponentSplitting, totalComponentRetraction,
    totalComponentSection, resolutionLayerTotalRetraction, resolutionLayerTotalCutSection,
    HomologicalComplex.unop, HomologicalComplex.unopFunctor]
  simp only [unop_comp, Category.assoc]

/-- The actual projected cycle lift includes into the next layer by
the signed matrix representative, with the original cycle inclusion. -/
theorem dualResolutionLayerBoundary_projectedCycle_inclusion (p q : ℤ) :
    HomologicalComplex.sectionBoundaryCycleLift
        ((K.resolutionLayerTotalShortComplex p).unopComplexes)
        (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes
        (q + p) (q + (p + 1))
        (K.dualResolutionLayerDegreewiseSplitting p (q + p))
        (K.dualResolutionLayerDegreewiseSplitting p (q + (p + 1))) ≫
      HomologicalComplex.cyclesMap (K.dualResolutionTailToSingleLayer (p + 1))
        (q + (p + 1)) ≫
      (K.dualResolutionLayerComplex (p + 1)).iCycles (q + (p + 1)) =
    (K.dualResolutionLayerComplex p).iCycles (q + p) ≫
      (K.resolutionLayerBoundaryMatrix p q).unop := by
  rw [HomologicalComplex.cyclesMap_i]
  rw [← Category.assoc, HomologicalComplex.sectionBoundaryCycleLift,
    HomologicalComplex.liftCycles_i]
  exact K.dualResolutionLayerBoundary_projectedRepresentative p q

/-- The actual unop matrix carries the retained row coordinates by the
original signed vertical component. This is the dual of the derived matrix law. -/
theorem dualResolutionLayerBoundaryMatrix_rowCoordinate (p q : ℤ) :
    (K.resolutionLayerBoundaryMatrix p q).unop ≫
        (K.resolutionLayerTotalDegreeIsoOfSum (p + 1) q (q + (p + 1)) rfl).inv.unop =
      (K.resolutionLayerTotalDegreeIsoOfSum p q (q + p) rfl).inv.unop ≫
        (q.negOnePow • (K.X q).d (p + 1) p).unop := by
  have h := congrArg Quiver.Hom.unop (K.resolutionLayerBoundaryMatrix_eq_vertical p q)
  simp only [unop_comp] at h
  apply (cancel_epi
    (K.resolutionLayerTotalDegreeIsoOfSum p q (q + p) rfl).hom.unop).1
  rw [Category.assoc]
  rw [h]
  rw [← Category.assoc, ← unop_comp, Iso.inv_hom_id, unop_id, Category.id_comp]

/-- The actual original vertical row map in the product-total category. -/
def dualResolutionVerticalRowMap (p : ℤ) :
    (K.flip.X p).unop ⟶ (K.flip.X (p + 1)).unop :=
  (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (K.flip.d (p + 1) p).op

/-- The projected native boundary cycle map is the original signed
vertical row cycles map, under the actual row cycle comparisons. -/
theorem dualResolutionLayerBoundary_signedRowCycles (p q : ℤ) :
    HomologicalComplex.sectionBoundaryCycleLift
        ((K.resolutionLayerTotalShortComplex p).unopComplexes)
        (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes
        (q + p) (q + (p + 1))
        (K.dualResolutionLayerDegreewiseSplitting p (q + p))
        (K.dualResolutionLayerDegreewiseSplitting p (q + (p + 1))) ≫
      HomologicalComplex.cyclesMap (K.dualResolutionTailToSingleLayer (p + 1))
        (q + (p + 1)) ≫
      (K.dualResolutionLayerRowCyclesAtSumIso (p + 1) q).hom =
    (K.dualResolutionLayerRowCyclesAtSumIso p q).hom ≫
      (q.negOnePow • HomologicalComplex.cyclesMap (K.dualResolutionVerticalRowMap p) q) := by
  apply (cancel_mono ((K.flip.X (p + 1)).unop.iCycles q)).1
  simp only [Category.assoc]
  rw [dualResolutionLayerRowCyclesAtSumIso_iCycles_coordinate,
    ← Category.assoc, dualResolutionLayerBoundary_projectedCycle_inclusion,
    Category.assoc, dualResolutionLayerBoundaryMatrix_rowCoordinate]
  rw [Linear.units_smul_comp, HomologicalComplex.cyclesMap_i,
    Linear.comp_units_smul, ← Category.assoc,
    dualResolutionLayerRowCyclesAtSumIso_iCycles_coordinate]
  change _ ≫ _ ≫ (q.negOnePow • (K.X q).d (p + 1) p).unop =
    _ ≫ _ ≫ (q.negOnePow • ((K.X q).d (p + 1) p).unop)
  rfl

/-- The actual tail boundary projected to the next layer becomes the
original signed vertical row homology map, with the native row comparisons. -/
theorem dualResolutionLayerBoundary_signedRowHomology (p q : ℤ) :
    (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.δ
        (q + p) (q + (p + 1)) (by change q + p + 1 = q + (p + 1); omega) ≫
      HomologicalComplex.homologyMap (K.dualResolutionTailToSingleLayer (p + 1))
        (q + (p + 1)) ≫
      (K.dualResolutionLayerRowHomologyAtSumIso (p + 1) q).hom =
    (K.dualResolutionLayerRowHomologyAtSumIso p q).hom ≫
      (q.negOnePow • HomologicalComplex.homologyMap (K.dualResolutionVerticalRowMap p) q) := by
  apply (cancel_epi ((K.dualResolutionLayerComplex p).homologyπ (q + p))).1
  simp only [Category.assoc]
  have hδ := HomologicalComplex.homologyπ_δ_comp_homologyMap_eq_sectionBoundaryCycleLift
    ((K.resolutionLayerTotalShortComplex p).unopComplexes)
    (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes (q + p) (q + (p + 1))
    (by change q + p + 1 = q + (p + 1); omega)
    (K.dualResolutionLayerDegreewiseSplitting p (q + p))
    (K.dualResolutionLayerDegreewiseSplitting p (q + (p + 1)))
    (K.dualResolutionTailToSingleLayer (p + 1))
  rw [← Category.assoc _ _
      (HomologicalComplex.homologyMap (K.dualResolutionTailToSingleLayer (p + 1))
        (q + (p + 1))), hδ]
  rw [Category.assoc, dualResolutionLayerRowAtSum_homologyπ,
    ← Category.assoc, dualResolutionLayerBoundary_signedRowCycles]
  rw [Category.assoc, Linear.units_smul_comp, HomologicalComplex.homologyπ_naturality,
    Linear.comp_units_smul, ← Category.assoc, ← dualResolutionLayerRowAtSum_homologyπ,
    Category.assoc]

private theorem layerBoundary_targetDegree_transport (p n : ℤ) {m : ℤ} (h : n + 1 = m) :
    (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (K.dualResolutionTailToSingleLayer (p + 1)) (n + 1) ≫
        (eqToIso (congrArg (K.dualResolutionLayerComplex (p + 1)).homology h)).hom =
      (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.δ n m h ≫
        HomologicalComplex.homologyMap (K.dualResolutionTailToSingleLayer (p + 1)) m := by
  subst m
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]

/-- The actual literal interval boundary composes to the signed original
row homology map through the actual layer comparisons, in full sum coordinates. -/
theorem dualResolutionLiteralBoundary_signedRowHomology (p q : ℤ) :
    K.dualResolutionTailSpectralObject.δ
        (homOfLE (show ((-(p + 2) : ℤ) : EInt) ≤ ((-(p + 1) : ℤ) : EInt) by simp))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
        (q + p) (q + p + 1) rfl ≫
      HomologicalComplex.homologyMap (K.dualResolutionLiteralCutoffIntervalIsoLayer (p + 1)).hom
        (q + p + 1) ≫
      (eqToIso (congrArg (K.dualResolutionLayerComplex (p + 1)).homology
        (show q + p + 1 = q + (p + 1) by omega))).hom ≫
      (K.dualResolutionLayerRowHomologyAtSumIso (p + 1) q).hom =
    HomologicalComplex.homologyMap (K.dualResolutionLiteralCutoffIntervalIsoLayer p).hom (q + p) ≫
      (K.dualResolutionLayerRowHomologyAtSumIso p q).hom ≫
      (q.negOnePow • HomologicalComplex.homologyMap (K.dualResolutionVerticalRowMap p) q) := by
  rw [← Category.assoc _ _
      (HomologicalComplex.homologyMap (K.dualResolutionLiteralCutoffIntervalIsoLayer (p + 1)).hom
        (q + p + 1)), dualResolutionLiteralBoundary_layerSquare]
  simp only [Category.assoc]
  rw [K.layerBoundary_targetDegree_transport p (q + p)
    (show q + p + 1 = q + (p + 1) by omega)]
  rw [← Category.assoc, dualResolutionLayerBoundary_signedRowHomology, Category.assoc]

/-- The actual source first-page row comparison in the same literal
cutoff endpoints and original sum degree used by the boundary calculation. -/
def dualResolutionTailE1LiteralSourceRowIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).X (p, q) ≅
      (K.flip.X p).unop.homology q :=
  K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
      coreE₁DecreasingCohomological (p, q)
      ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
      (by congr 1; omega) rfl (q + p) (by omega) ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (q + p)).mapIso
      (K.dualResolutionLiteralCutoffIntervalIsoLayer p) ≪≫
    K.dualResolutionLayerRowHomologyAtSumIso p q

/-- The actual target first-page row comparison shares the interval
endpoint and preserves the native next total degree before the sum transport. -/
def dualResolutionTailE1LiteralTargetRowIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).X (p + 1, q) ≅
      (K.flip.X (p + 1)).unop.homology q :=
  K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
      coreE₁DecreasingCohomological (p + 1, q)
      ((-(p + 2) : ℤ) : EInt) ((-(p + 1) : ℤ) : EInt)
      (by congr 1; omega) rfl (q + p + 1) (by omega) ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (q + p + 1)).mapIso
      (K.dualResolutionLiteralCutoffIntervalIsoLayer (p + 1)) ≪≫
    eqToIso (congrArg (K.dualResolutionLayerComplex (p + 1)).homology
      (show q + p + 1 = q + (p + 1) by omega)) ≪≫
    K.dualResolutionLayerRowHomologyAtSumIso (p + 1) q

private theorem firstPageRowIso_degree_transport (p q : ℤ) {n m : ℤ}
    (hn : n = coreE₁DecreasingCohomological.deg (p, q))
    (hm : m = coreE₁DecreasingCohomological.deg (p, q)) (h : n = m) :
    (K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
      coreE₁DecreasingCohomological (p, q)
      ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
      (by congr 1; omega) rfl n hn).hom ≫
      HomologicalComplex.homologyMap (K.dualResolutionLiteralCutoffIntervalIsoLayer p).hom n ≫
      (eqToIso (congrArg (K.dualResolutionLayerComplex p).homology h)).hom =
    (K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
      coreE₁DecreasingCohomological (p, q)
      ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
      (by congr 1; omega) rfl m hm).hom ≫
      HomologicalComplex.homologyMap (K.dualResolutionLiteralCutoffIntervalIsoLayer p).hom m := by
  subst m
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]

private def firstPageIntervalIndexIso {a b a' b' : EInt} (hab : a ≤ b) (hab' : a' ≤ b')
    (ha : a = a') (hb : b = b') :
    cokernel (K.dualResolutionTailEIntFunctor.map (homOfLE hab)) ≅
      cokernel (K.dualResolutionTailEIntFunctor.map (homOfLE hab')) := by
  subst a'
  subst b'
  exact Iso.refl _

private theorem firstPageRowIso_endpoint_transport (p q : ℤ)
    {a b a' b' : EInt} (ha : a = coreE₁DecreasingCohomological.i₁ (p, q))
    (hb : b = coreE₁DecreasingCohomological.i₂ (p, q))
    (ha' : a' = coreE₁DecreasingCohomological.i₁ (p, q))
    (hb' : b' = coreE₁DecreasingCohomological.i₂ (p, q))
    (ea : a = a') (eb : b = b') (n : ℤ) (hn : n = coreE₁DecreasingCohomological.deg (p, q)) :
    (K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
        coreE₁DecreasingCohomological (p, q) a b ha hb n hn).hom ≫
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map
        (K.firstPageIntervalIndexIso
          (coreE₁DecreasingCohomological.le₁₂' (p, q) ha hb)
          (coreE₁DecreasingCohomological.le₁₂' (p, q) ha' hb') ea eb).hom =
    (K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
        coreE₁DecreasingCohomological (p, q) a' b' ha' hb' n hn).hom := by
  subst a'
  subst b'
  simp only [firstPageIntervalIndexIso, Iso.refl_hom, Functor.map_id, Category.comp_id]

/-- The original target comparison is the next member of the same
actual row-iso family, through its genuine total-degree transport. -/
theorem dualResolutionTailE1LiteralTargetRowIso_eq (p q : ℤ) :
    (K.dualResolutionTailE1LiteralTargetRowIso p q).hom =
      (K.dualResolutionTailE1LiteralSourceRowIso (p + 1) q).hom := by
  dsimp only [dualResolutionTailE1LiteralTargetRowIso, dualResolutionTailE1LiteralSourceRowIso,
    Iso.trans_hom, Functor.mapIso_hom]
  have hcut : -(p + 2) = -((p + 1) + 1) := by omega
  have hi : ((-(p + 2) : ℤ) : EInt) = ((-((p + 1) + 1) : ℤ) : EInt) := congrArg (fun z : ℤ => (z : EInt)) hcut
  cases hi
  simp only [Category.assoc]
  rw [← Category.assoc _ _
      (eqToIso (congrArg (K.dualResolutionLayerComplex (p + 1)).homology
        (show q + p + 1 = q + (p + 1) by omega))).hom]
  exact congrArg (fun t => t ≫ (K.dualResolutionLayerRowHomologyAtSumIso (p + 1) q).hom)
    (K.firstPageRowIso_degree_transport (p + 1) q (by omega) (by omega) (by omega))

/-- The full first differential of the same native product-tail spectral
sequence is the actual signed original vertical row homology map. -/
theorem dualResolutionTailE1_signedRowHomology (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).d (p, q) (p + 1, q) ≫
        (K.dualResolutionTailE1LiteralTargetRowIso p q).hom =
      (K.dualResolutionTailE1LiteralSourceRowIso p q).hom ≫
        (q.negOnePow • HomologicalComplex.homologyMap (K.dualResolutionVerticalRowMap p) q) := by
  have hpq : (ComplexShape.up' ((1, 0) : ℤ × ℤ)).Rel (p, q) (p + 1, q) := by
    change (p, q) + (1, 0) = (p + 1, q)
    ext <;> simp
  rw [K.dualResolutionTailSpectralObject.spectralSequence_first_page_d_eq
    coreE₁DecreasingCohomological (p, q) (p + 1, q) hpq
    ((-(p + 2) : ℤ) : EInt) ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
    (by congr 1; omega) (by congr 1; omega) rfl (q + p) (q + p + 1) (by omega) rfl]
  dsimp only [dualResolutionTailE1LiteralTargetRowIso, dualResolutionTailE1LiteralSourceRowIso,
    Iso.trans_hom, Functor.mapIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [dualResolutionLiteralBoundary_signedRowHomology]

/-- The actual original horizontal-homology resolution complex, dualized
in the original product-total category and retaining all integer indices. -/
def dualResolutionHorizontalHomologyComplex (q : ℤ) : CochainComplex D ℤ :=
  (K.flip.verticalHomologyComplexOfShapes q).unop

/-- The actual signed homology-resolution complex dictated by the native
first differential, before its phase untwisting. -/
def dualResolutionSignedHorizontalHomologyComplex (q : ℤ) : CochainComplex D ℤ :=
  (K.dualResolutionHorizontalHomologyComplex q).verticalIntegerSignTwist q

/-- The original row cohomology is the actual term of the dual horizontal
homology-resolution complex through the native homology-unop comparison. -/
def dualResolutionRowHomologyTermIso (p q : ℤ) :
    (K.flip.X p).unop.homology q ≅
      (K.dualResolutionHorizontalHomologyComplex q).X p :=
  (K.flip.X p).homologyUnop q

/-- The actual row homology term comparison preserves the original
vertical resolution differential through native opposite homology naturality. -/
theorem dualResolutionRowHomologyTermIso_naturality (p q : ℤ) :
    HomologicalComplex.homologyMap (K.dualResolutionVerticalRowMap p) q ≫
        (K.dualResolutionRowHomologyTermIso (p + 1) q).hom =
      (K.dualResolutionRowHomologyTermIso p q).hom ≫
        (K.dualResolutionHorizontalHomologyComplex q).d p (p + 1) := by
  let φ := K.dualResolutionVerticalRowMap p
  have h := HomologicalComplex.homologyOp_hom_naturality φ q
  have hu := congrArg Quiver.Hom.unop h
  dsimp only [dualResolutionRowHomologyTermIso, HomologicalComplex.homologyUnop,
    dualResolutionHorizontalHomologyComplex] at hu ⊢
  simp only [unop_comp, HomologicalComplex.op_unop, Opposite.unop_op] at hu
  apply (cancel_mono ((K.flip.X (p + 1)).unop.homologyOp q).hom.unop).1
  simp only [Category.assoc]
  rw [← unop_comp, Iso.inv_hom_id, unop_id, Category.comp_id]
  exact hu.symm

/-- The actual first-page object comparison with the original signed
horizontal-homology resolution term. -/
def dualResolutionTailE1TermIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).X (p, q) ≅
      (K.dualResolutionSignedHorizontalHomologyComplex q).X p :=
  K.dualResolutionTailE1LiteralSourceRowIso p q ≪≫ K.dualResolutionRowHomologyTermIso p q

/-- The actual first-page differential preserves the original signed
homology-resolution differential under the native term comparison. -/
theorem dualResolutionTailE1TermIso_d (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).d (p, q) (p + 1, q) ≫
        (K.dualResolutionTailE1TermIso (p + 1) q).hom =
      (K.dualResolutionTailE1TermIso p q).hom ≫
        (K.dualResolutionSignedHorizontalHomologyComplex q).d p (p + 1) := by
  dsimp only [dualResolutionTailE1TermIso, Iso.trans_hom]
  rw [← Category.assoc, ← dualResolutionTailE1LiteralTargetRowIso_eq,
    dualResolutionTailE1_signedRowHomology, Category.assoc,
    Linear.units_smul_comp, dualResolutionRowHomologyTermIso_naturality,
    Linear.comp_units_smul]
  rfl

/-- The actual first-page short complex identifies with the original
signed horizontal-homology resolution short complex, retaining both actual maps. -/
def dualResolutionTailE1ShortComplexIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).sc' (p - 1, q) (p, q) (p + 1, q) ≅
      (K.dualResolutionSignedHorizontalHomologyComplex q).sc' (p - 1) p (p + 1) :=
  ShortComplex.isoMk (K.dualResolutionTailE1TermIso (p - 1) q)
    (K.dualResolutionTailE1TermIso p q) (K.dualResolutionTailE1TermIso (p + 1) q)
    (by
      have h := K.dualResolutionTailE1TermIso_d (p - 1) q
      have hp : p - 1 + 1 = p := by omega
      simpa only [hp] using h.symm)
    (K.dualResolutionTailE1TermIso_d p q).symm

/-- The native second page of the same actual spectral sequence is the
homology of the original signed horizontal-homology resolution complex. -/
def dualResolutionTailE2SignedHomologyIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 2).X (p, q) ≅
      (K.dualResolutionSignedHorizontalHomologyComplex q).homology p :=
  ((K.dualResolutionTailSpectralSequence).iso 1 2 (p, q) rfl le_rfl).symm ≪≫
    ((K.dualResolutionTailSpectralSequence).page 1).homologyIsoSc'
      (p - 1, q) (p, q) (p + 1, q)
      ((ComplexShape.up' ((1, 0) : ℤ × ℤ)).prev_eq' (by
        change (p - 1, q) + (1, 0) = (p, q)
        ext <;> simp))
      ((ComplexShape.up' ((1, 0) : ℤ × ℤ)).next_eq' (by
        change (p, q) + (1, 0) = (p + 1, q)
        ext <;> simp)) ≪≫
    ShortComplex.homologyMapIso (K.dualResolutionTailE1ShortComplexIso p q) ≪≫
    ((K.dualResolutionSignedHorizontalHomologyComplex q).homologyIsoSc'
      (p - 1) p (p + 1) (CochainComplex.prev ℤ p) (CochainComplex.next ℤ p)).symm

/-- Phase untwisting identifies that same native second page with the
homology of the actual original horizontal-homology resolution complex. -/
def dualResolutionTailE2HomologyResolutionIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 2).X (p, q) ≅
      (K.dualResolutionHorizontalHomologyComplex q).homology p :=
  K.dualResolutionTailE2SignedHomologyIso p q ≪≫
    (K.dualResolutionHorizontalHomologyComplex q).verticalIntegerSignTwistHomologyIso q p

end HomologicalComplex₂
