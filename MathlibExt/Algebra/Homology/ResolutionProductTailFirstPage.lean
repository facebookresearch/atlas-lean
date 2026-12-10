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

public import MathlibExt.Algebra.Homology.ResolutionProductLayerExact
public import MathlibExt.Algebra.Homology.ShortComplex.ComplexesOpposite
public import MathlibExt.Algebra.Homology.ResolutionProductLayerRow
public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject

/-!
# The first page and the actual single-layer total

The quotient of adjacent product tails is identified with the actual layer
total by the cokernel universal property of their derived short exact
sequence. The first-page comparison uses that quotient in the same native
spectral object and spectral sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The dual of the actual layer total, with the original horizontal and
resolution degrees. -/
def dualResolutionLayerComplex (p : ℤ) : CochainComplex D ℤ :=
  (K.resolutionLayerTotalShortComplex p).unopComplexes.X₃

/-- The actual adjacent-tail quotient is the single-layer total by its
native cokernel universal property. -/
def dualResolutionAdjacentQuotientIsoLayer (p : ℤ) :
    cokernel (K.dualResolutionTailMap p (p + 1) (by omega)) ≅
      K.dualResolutionLayerComplex p :=
  (cokernelIsCokernel (K.dualResolutionTailMap p (p + 1) (by omega))).coconePointUniqueUpToIso
    (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.gIsCokernel

/-- The actual adjacent quotient comparison retains the original
tail-to-layer projection through the native cokernel universal property. -/
@[reassoc]
theorem dualResolutionAdjacentQuotientIsoLayer_π_hom (p : ℤ) :
    cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega)) ≫
        (K.dualResolutionAdjacentQuotientIsoLayer p).hom =
      (K.resolutionLayerTotalShortComplex p).unopComplexes.g :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom
    (K.resolutionLayerTotalShortComplex_shortExact p).unopComplexes.gIsCokernel WalkingParallelPair.one

/-- Transport of the two actual cutoff indices retains the same tail
maps and cokernel, with proof irrelevance for their order witnesses. -/
def dualResolutionTailQuotientIsoOfIndicesEq
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    cokernel (K.dualResolutionTailMap a₁ b₁ h₁) ≅
      cokernel (K.dualResolutionTailMap a₂ b₂ h₂) := by
  subst a₂
  subst b₂
  exact Iso.refl _

/-- The native first-page interval is the same actual adjacent quotient,
transported only across the two original integer cutoff equalities. -/
def dualResolutionTailIntervalIsoLayer (p : ℤ) :
    K.dualResolutionTailIntervalComplex p ≅ K.dualResolutionLayerComplex p := by
  change cokernel (K.dualResolutionTailMap (-(-p)) (-(-p - 1)) (by omega)) ≅ _
  exact K.dualResolutionTailQuotientIsoOfIndicesEq
    (by omega) (show p ≤ p + 1 by omega) (by omega) (by omega) ≪≫
      K.dualResolutionAdjacentQuotientIsoLayer p

/-- The actual cutoff interval with literal negative tail endpoints. -/
abbrev dualResolutionLiteralCutoffInterval (p : ℤ) : CochainComplex D ℤ :=
  cokernel (K.dualResolutionTailEIntFunctor.map
    (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)))

/-- The literal cutoff interval is the original adjacent tail quotient,
transported only across the two actual double-negative index equalities. -/
def dualResolutionLiteralCutoffIntervalIsoLayer (p : ℤ) :
    K.dualResolutionLiteralCutoffInterval p ≅ K.dualResolutionLayerComplex p := by
  change cokernel (K.dualResolutionTailMap (-(-p)) (-(-(p + 1))) (by omega)) ≅ _
  exact K.dualResolutionTailQuotientIsoOfIndicesEq
    (by omega) (show p ≤ p + 1 by omega) (by omega) (by omega) ≪≫
      K.dualResolutionAdjacentQuotientIsoLayer p

/-- The actual first page of the same native spectral sequence is the
cohomology of the actual single-layer total. -/
def dualResolutionTailSpectralSequenceE1LayerIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).X (p, q) ≅
      (K.dualResolutionLayerComplex p).homology (p + q) :=
  K.dualResolutionTailSpectralSequenceE1IntervalIso p q ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) (p + q)).mapIso
      (K.dualResolutionTailIntervalIsoLayer p)

/-- The actual single-layer cohomology is cohomology of its original
unbounded integer row, with the resolution degree retained. -/
def dualResolutionLayerRowHomologyViaChainIso (p q : ℤ) :
    (K.dualResolutionLayerComplex p).homology (p + q) ≅
      (K.flip.X p).unop.homology q := by
  letI := K.hasTotal_resolutionSingleLayer p
  let e := K.resolutionLayerTotalRowHomologyIso p (p + q)
  have hq : p + q - p = q := by omega
  exact ((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).homologyUnop (p + q) ≪≫
    e.unop.symm ≪≫
    (eqToIso (congrArg (fun i => Opposite.unop ((K.flip.X p).homology i)) hq)) ≪≫
    ((K.flip.X p).homologyUnop q).symm

/-- The actual dual layer complex identifies with the original translated
row through native unop of the original layer complex iso. -/
def dualResolutionLayerTranslatedRowIso (p : ℤ) :
    K.dualResolutionLayerComplex p ≅ (K.resolutionLayerTranslatedRow p).unop := by
  letI := K.hasTotal_resolutionSingleLayer p
  exact ((HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).mapIso
    (K.resolutionLayerTotalRowIso p).op).symm

/-- The native cycle and homology projection square of that actual
dual layer-to-row complex comparison. -/
@[reassoc]
theorem dualResolutionLayerTranslatedRowIso_homologyπ (p n : ℤ) :
    (K.dualResolutionLayerComplex p).homologyπ n ≫
        HomologicalComplex.homologyMap (K.dualResolutionLayerTranslatedRowIso p).hom n =
      HomologicalComplex.cyclesMap (K.dualResolutionLayerTranslatedRowIso p).hom n ≫
        (K.resolutionLayerTranslatedRow p).unop.homologyπ n :=
  HomologicalComplex.homologyπ_naturality (K.dualResolutionLayerTranslatedRowIso p).hom n

/-- The actual translated cochain row retains the full original integer
row and its native restriction cycle isomorphism. -/
def dualResolutionTranslatedRowCyclesIso (p n : ℤ) :
    (K.resolutionLayerTranslatedRow p).unop.cycles n ≅
      (K.flip.X p).unop.cycles (n - p) := by
  let e := (ComplexShape.integerDownTranslateEmbedding p).op
  change (((K.flip.X p).unop).restriction e).cycles n ≅ _
  exact ((K.flip.X p).unop).restrictionCyclesIso e n (n + 1)
    (CochainComplex.next ℤ n)
    (show e.f n = n - p from rfl)
    (show e.f (n + 1) = (n + 1) - p from rfl)
    (by rw [CochainComplex.next]; omega)

/-- The actual layer cycles identify with original row cycles through
the same complex comparison and original integer translation. -/
def dualResolutionLayerRowCyclesIso (p n : ℤ) :
    (K.dualResolutionLayerComplex p).cycles n ≅
      (K.flip.X p).unop.cycles (n - p) :=
  (HomologicalComplex.cyclesFunctor D (ComplexShape.up ℤ) n).mapIso
      (K.dualResolutionLayerTranslatedRowIso p) ≪≫
    K.dualResolutionTranslatedRowCyclesIso p n

/-- Native homology of the same cochain restriction retains the original
integer row degree and every neighboring translated index. -/
def dualResolutionTranslatedRowHomologyIso (p n : ℤ) :
    (K.resolutionLayerTranslatedRow p).unop.homology n ≅
      (K.flip.X p).unop.homology (n - p) := by
  let e := (ComplexShape.integerDownTranslateEmbedding p).op
  change (((K.flip.X p).unop).restriction e).homology n ≅ _
  exact ((K.flip.X p).unop).restrictionHomologyIso e (n - 1) n (n + 1)
    (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    (show e.f (n - 1) = (n - 1) - p from rfl)
    (show e.f n = n - p from rfl)
    (show e.f (n + 1) = (n + 1) - p from rfl)
    (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]; omega)

/-- The same actual cochain row comparison supplies the homology iso
that is compatible with the native cycle comparison. -/
def dualResolutionLayerRowHomologyAtDegreeIso (p n : ℤ) :
    (K.dualResolutionLayerComplex p).homology n ≅
      (K.flip.X p).unop.homology (n - p) :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapIso
      (K.dualResolutionLayerTranslatedRowIso p) ≪≫
    K.dualResolutionTranslatedRowHomologyIso p n

/-- The actual layer row cycle and homology comparisons retain the
native homology projection of the full original integer row. -/
@[reassoc]
theorem dualResolutionLayerRowIso_homologyπ (p n : ℤ) :
    (K.dualResolutionLayerComplex p).homologyπ n ≫
        (K.dualResolutionLayerRowHomologyAtDegreeIso p n).hom =
      (K.dualResolutionLayerRowCyclesIso p n).hom ≫
        (K.flip.X p).unop.homologyπ (n - p) := by
  let e := (ComplexShape.integerDownTranslateEmbedding p).op
  dsimp only [dualResolutionLayerRowHomologyAtDegreeIso, dualResolutionLayerRowCyclesIso,
    Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc]
  have hr := ((K.flip.X p).unop).homologyπ_restrictionHomologyIso_hom
    e (n - 1) n (n + 1) (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    (show e.f (n - 1) = (n - 1) - p from rfl)
    (show e.f n = n - p from rfl)
    (show e.f (n + 1) = (n + 1) - p from rfl)
    (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]; omega)
  exact congrArg (fun t =>
    HomologicalComplex.cyclesMap (K.dualResolutionLayerTranslatedRowIso p).hom n ≫ t) hr

/-- Inclusion of actual row cycles is the original layer cycle inclusion
followed by the actual degree comparison, with no supplied cycle map. -/
@[reassoc]
theorem dualResolutionLayerRowCyclesIso_iCycles (p n : ℤ) :
    (K.dualResolutionLayerRowCyclesIso p n).hom ≫
        (K.flip.X p).unop.iCycles (n - p) =
      (K.dualResolutionLayerComplex p).iCycles n ≫
        (K.resolutionLayerTotalDegreeIso p n).inv.unop := by
  let e := (ComplexShape.integerDownTranslateEmbedding p).op
  dsimp only [dualResolutionLayerRowCyclesIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc]
  have hr := ((K.flip.X p).unop).restrictionCyclesIso_hom_iCycles e n (n + 1)
    (CochainComplex.next ℤ n) (show e.f n = n - p from rfl)
    (show e.f (n + 1) = (n + 1) - p from rfl)
    (by rw [CochainComplex.next]; omega)
  rw [hr, ← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc]
  rfl

/-- The actual cycle comparison in the original row coordinate `q`,
retaining the total-degree equation `q+p`. -/
def dualResolutionLayerRowCyclesAtSumIso (p q : ℤ) :
    (K.dualResolutionLayerComplex p).cycles (q + p) ≅
      (K.flip.X p).unop.cycles q :=
  K.dualResolutionLayerRowCyclesIso p (q + p) ≪≫
    eqToIso (congrArg (fun i => (K.flip.X p).unop.cycles i)
      (show q + p - p = q by omega))

/-- The compatible native homology comparison in the same original
row coordinate and total degree. -/
def dualResolutionLayerRowHomologyAtSumIso (p q : ℤ) :
    (K.dualResolutionLayerComplex p).homology (q + p) ≅
      (K.flip.X p).unop.homology q :=
  K.dualResolutionLayerRowHomologyAtDegreeIso p (q + p) ≪≫
    eqToIso (congrArg (fun i => (K.flip.X p).unop.homology i)
      (show q + p - p = q by omega))

private theorem row_homologyπ_index_naturality (R : CochainComplex D ℤ)
    {i j : ℤ} (h : i = j) :
    R.homologyπ i ≫ (eqToIso (congrArg R.homology h)).hom =
      (eqToIso (congrArg R.cycles h)).hom ≫ R.homologyπ j := by
  subst j
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

private theorem row_iCycles_index_naturality (R : CochainComplex D ℤ)
    {i j : ℤ} (h : i = j) :
    (eqToIso (congrArg R.cycles h)).hom ≫ R.iCycles j =
      R.iCycles i ≫ (R.XIsoOfEq h).hom := by
  subst j
  simp only [eqToIso_refl, Iso.refl_hom, HomologicalComplex.XIsoOfEq_rfl,
    Category.comp_id, Category.id_comp]

private theorem row_unop_index_iso_cancel (R : ChainComplex Dᵒᵖ ℤ)
    {i j : ℤ} (h : i = j) :
    (R.XIsoOfEq h).hom.unop ≫ (R.unop.XIsoOfEq h).hom = 𝟙 _ := by
  subst j
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, unop_id, Category.id_comp]

/-- The actual cycle and homology comparisons commute with the native
row homology projection in the original sum coordinates. -/
@[reassoc]
theorem dualResolutionLayerRowAtSum_homologyπ (p q : ℤ) :
    (K.dualResolutionLayerComplex p).homologyπ (q + p) ≫
        (K.dualResolutionLayerRowHomologyAtSumIso p q).hom =
      (K.dualResolutionLayerRowCyclesAtSumIso p q).hom ≫
        (K.flip.X p).unop.homologyπ q := by
  have h := K.dualResolutionLayerRowIso_homologyπ p (q + p)
  dsimp only [dualResolutionLayerRowHomologyAtSumIso, dualResolutionLayerRowCyclesAtSumIso,
    Iso.trans_hom]
  rw [← Category.assoc, h, Category.assoc]
  exact congrArg (fun t => (K.dualResolutionLayerRowCyclesIso p (q + p)).hom ≫ t)
    (row_homologyπ_index_naturality (K.flip.X p).unop (show q + p - p = q by omega))

/-- The original-sum cycle comparison retains the actual degree
coordinate map into the original unbounded row. -/
@[reassoc]
theorem dualResolutionLayerRowCyclesAtSumIso_iCycles (p q : ℤ) :
    (K.dualResolutionLayerRowCyclesAtSumIso p q).hom ≫
        (K.flip.X p).unop.iCycles q =
      (K.dualResolutionLayerComplex p).iCycles (q + p) ≫
        (K.resolutionLayerTotalDegreeIso p (q + p)).inv.unop ≫
        ((K.flip.X p).unop.XIsoOfEq (show q + p - p = q by omega)).hom := by
  dsimp only [dualResolutionLayerRowCyclesAtSumIso, Iso.trans_hom]
  rw [Category.assoc, row_iCycles_index_naturality,
    ← Category.assoc, dualResolutionLayerRowCyclesIso_iCycles, Category.assoc]

/-- The original-sum row cycle comparison includes by the exact
retained coproduct coordinate used by the actual signed matrix. -/
@[reassoc]
theorem dualResolutionLayerRowCyclesAtSumIso_iCycles_coordinate (p q : ℤ) :
    (K.dualResolutionLayerRowCyclesAtSumIso p q).hom ≫
        (K.flip.X p).unop.iCycles q =
      (K.dualResolutionLayerComplex p).iCycles (q + p) ≫
        (K.resolutionLayerTotalDegreeIsoOfSum p q (q + p) rfl).inv.unop := by
  rw [dualResolutionLayerRowCyclesAtSumIso_iCycles,
    K.resolutionLayerTotalDegreeIso_inv_index_transport, unop_comp]
  simp only [Category.assoc]
  have h : ((K.flip.X p).XIsoOfEq (show q + p - p = q by omega)).hom.unop ≫
      ((K.flip.X p).unop.XIsoOfEq (show q + p - p = q by omega)).hom = 𝟙 _ := by
    exact row_unop_index_iso_cancel (K.flip.X p) (show q + p - p = q by omega)
  rw [← Category.assoc _ _
      (((K.flip.X p).unop.XIsoOfEq (show q + p - p = q by omega)).hom),
    h, Category.comp_id]

/-- The actual first-page row homology comparison, with the native
cochain cycle/homology route and the original total degree. -/
def dualResolutionLayerRowHomologyIso (p q : ℤ) :
    (K.dualResolutionLayerComplex p).homology (p + q) ≅
      (K.flip.X p).unop.homology q :=
  K.dualResolutionLayerRowHomologyAtDegreeIso p (p + q) ≪≫
    eqToIso (congrArg (fun i => (K.flip.X p).unop.homology i)
      (show p + q - p = q by omega))

/-- The native first page of the same actual spectral sequence is the
horizontal cohomology of the original chosen bicomplex row. -/
def dualResolutionTailSpectralSequenceE1RowIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).X (p, q) ≅
      (K.flip.X p).unop.homology q :=
  K.dualResolutionTailSpectralSequenceE1LayerIso p q ≪≫
    K.dualResolutionLayerRowHomologyIso p q

/-- An actual zero resolution row gives a zero first-page object in the
same native spectral sequence, with no first-quadrant restriction on `q`. -/
theorem dualResolutionTailSpectralSequenceE1_isZero (p : ℤ)
    (hp : ∀ q, IsZero ((K.X q).X p)) (q : ℤ) :
    IsZero (((K.dualResolutionTailSpectralSequence).page 1).X (p, q)) := by
  letI := K.hasTotal_resolutionSingleLayer p
  have hL := (K.resolutionLayerTotal_homology_isZero p hp (p + q)).unop
  have hcoh : IsZero ((K.dualResolutionLayerComplex p).homology (p + q)) :=
    hL.of_iso (((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).homologyUnop (p + q))
  exact hcoh.of_iso (K.dualResolutionTailSpectralSequenceE1LayerIso p q)

end HomologicalComplex₂
