/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFiveTermTransgressionExact
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityEdges
import Mathlib.Tactic

/-!
# Ordinary-target transgression rows of the original Postnikov sequence

For an input supported in nonnegative degrees, the original d2 map at
(0,1)→(2,0) has genuine infinity as its kernel and cokernel. The original
zero-column quotient edge and first-row inclusion edge then give exact
rows with the actual ordinary right-derived cohomology in degrees one
and two. The ordinary-composition comparison is a separate obligation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]
  (F : C ⥤ D) [F.Additive] (X : DerivedCategory.Plus C) [X.IsGE 0]

private abbrev E := F.nativeRightDerivedPostnikovSpectralSequence X
private def hNeg : ∀ pq : ℤ × ℤ, pq.1 < 0 →
    IsZero (((E F X).page 2 (by decide)).X pq) :=
  fun pq h => F.nativeRightDerivedPostnikov_initial_negative X pq.1 pq.2 h
private def hLow : ∀ pq : ℤ × ℤ, pq.2 < 0 →
    IsZero (((E F X).page 2 (by decide)).X pq) :=
  fun pq h => F.nativeRightDerivedPostnikov_initial_below X 0 pq.1 pq.2 h

/-- **Original Postnikov transgression.** The map is the actual differential
of the same original integer second page.

Source: derived here. -/
abbrev nativePostnikovTransgression :
    ((F.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X (0, 1) ⟶
      ((F.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X (2, 0) :=
  (E F X).nativeFiveTermTransgression

/-- **Ordinary first-degree edge to the second page.** The original
quotient edge to genuine infinity is followed by its actual d2-kernel inclusion.

Source: derived here. -/
def nativePostnikovFiveTermDegreeOneMap :
    (DerivedCategory.Plus.homologyFunctor D 1).obj (F.rightDerivedFunctorPlus.obj X) ⟶
      ((F.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X (0, 1) :=
  F.nativeRightDerivedPostnikovZeroColumnEdge X 0 1 (by decide) ≫
    (E F X).nativeFiveTermKernelInclusion (hNeg F X) (hLow F X)

/-- **Second-page edge into ordinary degree two.** The original d2 quotient
projection is followed by the same original first-row image inclusion.

Source: derived here. -/
def nativePostnikovFiveTermDegreeTwoMap :
    ((F.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X (2, 0) ⟶
      (DerivedCategory.Plus.homologyFunctor D 2).obj (F.rightDerivedFunctorPlus.obj X) :=
  (E F X).nativeFiveTermCokernelProjection (hNeg F X) (hLow F X) ≫
    F.nativeRightDerivedPostnikovFirstRowEdge X 0 2 (by decide)

/-- **Ordinary first-degree transgression row.** The original kernel edge
followed by d2 has zero composite.

Source: derived here. -/
def nativePostnikovFiveTermDegreeOneRow : ShortComplex D :=
  ShortComplex.mk (F.nativePostnikovFiveTermDegreeOneMap X)
    (F.nativePostnikovTransgression X) (by
      simp only [nativePostnikovFiveTermDegreeOneMap, Category.assoc,
        nativeFiveTermKernelInclusion, kernel.condition, comp_zero])

/-- **Ordinary second-degree transgression row.** The original d2 map
followed by the ordinary cokernel edge has zero composite.

Source: derived here. -/
def nativePostnikovFiveTermDegreeTwoRow : ShortComplex D :=
  ShortComplex.mk (F.nativePostnikovTransgression X)
    (F.nativePostnikovFiveTermDegreeTwoMap X) (by
      simp only [nativePostnikovFiveTermDegreeTwoMap, ← Category.assoc,
        nativeFiveTermCokernelProjection, cokernel.condition, zero_comp])

/-- **Exactness at E2(0,1).** The actual ordinary degree-one quotient edge
is epi onto the genuine d2 kernel, so the original row is exact.

Source: derived here. -/
theorem nativePostnikovFiveTermDegreeOneRow_exact :
    (F.nativePostnikovFiveTermDegreeOneRow X).Exact := by
  exact (E F X).nativeFiveTermKernelRow_precompose_epi (hNeg F X) (hLow F X)
    (F.nativeRightDerivedPostnikovZeroColumnEdge X 0 1 (by decide))

/-- **Exactness at E2(2,0).** The genuine d2 cokernel embeds through the
actual first-row edge in ordinary degree-two cohomology.

Source: derived here. -/
theorem nativePostnikovFiveTermDegreeTwoRow_exact :
    (F.nativePostnikovFiveTermDegreeTwoRow X).Exact := by
  exact (E F X).nativeFiveTermCokernelRow_postcompose_mono (hNeg F X) (hLow F X)
    (F.nativeRightDerivedPostnikovFirstRowEdge X 0 2 (by decide))

private abbrev B := F.nativeRightDerivedPostnikovFilteredObject X 1
private abbrev Sgrade := FilteredObject.gradedPieceSequence
  (homOfLE (show (1 : ℤ) ≤ 2 by decide)) (B F X)

private def eLeft : (B F X).filtration.obj 1 ≅
    ((E F X).page 2 (by decide)).X (1, 0) :=
  (F.nativeRightDerivedPostnikovFirstRowInfinityIso X 0 1 (by decide)).symm ≪≫
    (E F X).nativeFiveTermFirstPoleInfinityIso (hNeg F X) (hLow F X)

private def eMid : (B F X).filtration.obj 2 ≅
    (DerivedCategory.Plus.homologyFunctor D 1).obj (F.rightDerivedFunctorPlus.obj X) :=
  F.nativeRightDerivedPostnikovFilteredObjectFullIso X 1 2 (by decide)

private def eRight : (Sgrade F X).X₃ ≅ nativeInfinityPage (E F X) (0, 1) :=
  (F.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X 0 0 1
    (by decide) (by decide)).symm

/-- **Initial ordinary five-term map.** Transport the original graded-row
inclusion through the genuine first-pole, full-image and grade comparisons.

Source: derived here. -/
def nativePostnikovFiveTermFirstMap :
    ((F.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X (1, 0) ⟶
      (DerivedCategory.Plus.homologyFunctor D 1).obj (F.rightDerivedFunctorPlus.obj X) := by
  exact (eLeft F X).inv ≫ (Sgrade F X).f ≫ (eMid F X).hom

/-- **Ordinary quotient onto the genuine zero-column pole.** The original
cokernel row at cuts 1→2 gives the degree-one quotient edge.

Source: derived here. -/
def nativePostnikovFiveTermFirstQuotient :
    (DerivedCategory.Plus.homologyFunctor D 1).obj (F.rightDerivedFunctorPlus.obj X) ⟶
      nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (0, 1) := by
  exact (eMid F X).inv ≫ (Sgrade F X).g ≫ (eRight F X).hom

/-- **Original first-degree short complex.** The initial map and genuine
zero-column quotient retain the original exact filtration row.

Source: derived here. -/
def nativePostnikovFiveTermFirstDegreeRow : ShortComplex D := by
  refine ShortComplex.mk (F.nativePostnikovFiveTermFirstMap X)
    (F.nativePostnikovFiveTermFirstQuotient X) ?_
  simp only [nativePostnikovFiveTermFirstMap, nativePostnikovFiveTermFirstQuotient,
    Category.assoc, Iso.hom_inv_id_assoc, ShortComplex.zero_assoc, zero_comp, comp_zero]

/-- **Exactness of the original first-degree row.** The native short exact
sequence of the canonical filtration at cuts 1→2 supplies exactness.

Source: derived here. -/
theorem nativePostnikovFiveTermFirstDegreeRow_exact :
    (F.nativePostnikovFiveTermFirstDegreeRow X).Exact := by
  let e : Sgrade F X ≅ F.nativePostnikovFiveTermFirstDegreeRow X :=
    ShortComplex.isoMk (eLeft F X) (eMid F X) (eRight F X)
      (by simp [nativePostnikovFiveTermFirstDegreeRow,
        nativePostnikovFiveTermFirstMap, Category.assoc])
      (by simp [nativePostnikovFiveTermFirstDegreeRow,
        nativePostnikovFiveTermFirstQuotient, Category.assoc])
  exact (ShortComplex.exact_iff_of_iso e).mp
    (FilteredObject.gradedPieceSequence_shortExact
      (homOfLE (show (1 : ℤ) ≤ 2 by decide)) (B F X)).exact

/-- **Monic initial five-term map.** The original image transition is
monic and the endpoint comparisons are isomorphisms.

Source: derived here. -/
instance nativePostnikovFiveTermFirstMap_mono :
    Mono (F.nativePostnikovFiveTermFirstMap X) := by
  unfold nativePostnikovFiveTermFirstMap
  infer_instance

/-- **Canonical zero-column quotient.** The transported filtration row
quotient is exactly the original zero-column edge into genuine infinity.

Source: derived here. -/
theorem nativePostnikovFiveTermFirstQuotient_eq :
    F.nativePostnikovFiveTermFirstQuotient X =
      F.nativeRightDerivedPostnikovZeroColumnEdge X 0 1 (by decide) := by
  simp only [nativePostnikovFiveTermFirstQuotient, eMid, eRight, Sgrade, B,
    FilteredObject.gradedPieceSequence, ShortComplex.cokernelSequence,
    nativeRightDerivedPostnikovZeroColumnEdge,
    nativeRightDerivedPostnikovZeroColumnUpperIso,
    nativeRightDerivedPostnikovZeroColumnInfinityReader,
    nativeRightDerivedPostnikovCanonicalInfinityReader, zero_add,
    Iso.symm_hom, Category.assoc]

/-- **First ordinary-to-E2 row.** The original zero-column kernel inclusion
turns the first-degree quotient into the actual E2(0,1) edge.

Source: derived here. -/
def nativePostnikovFiveTermInitialRow : ShortComplex D := by
  refine ShortComplex.mk (F.nativePostnikovFiveTermFirstMap X)
    (F.nativePostnikovFiveTermDegreeOneMap X) ?_
  rw [nativePostnikovFiveTermDegreeOneMap,
    ← nativePostnikovFiveTermFirstQuotient_eq]
  simpa only [Category.assoc, zero_comp] using
    congrArg (fun k => k ≫ (E F X).nativeFiveTermKernelInclusion (hNeg F X) (hLow F X))
      (F.nativePostnikovFiveTermFirstDegreeRow X).zero

/-- **Exactness at ordinary degree one.** The first-degree filtration row
is exact; the original genuine kernel inclusion is monic.

Source: derived here. -/
theorem nativePostnikovFiveTermInitialRow_exact :
    (F.nativePostnikovFiveTermInitialRow X).Exact := by
  let φ : F.nativePostnikovFiveTermFirstDegreeRow X ⟶
      F.nativePostnikovFiveTermInitialRow X :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _
      τ₃ := (E F X).nativeFiveTermKernelInclusion (hNeg F X) (hLow F X)
      comm₁ := by simp [nativePostnikovFiveTermFirstDegreeRow,
        nativePostnikovFiveTermInitialRow]
      comm₂ := by simp [nativePostnikovFiveTermFirstDegreeRow,
        nativePostnikovFiveTermInitialRow, nativePostnikovFiveTermDegreeOneMap,
        nativePostnikovFiveTermFirstQuotient_eq] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (F.nativePostnikovFiveTermFirstDegreeRow_exact X)

end CategoryTheory.Functor
