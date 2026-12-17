/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusHorizontalTruncation
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingleNormalization
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.SinglePage
public import MathlibExt.Algebra.Homology.SpectralObject.FiveTermCohomological

/-!
# Truncation maps and the axes of the same right-derived spectral sequence

The page and interval maps are those of the existing native RF-truncation sequence.
The full interval is the actual derived cohomology object. On connective inputs,
the `[0, top)` interval identifies with it through the actual degree-zero truncation
projection. The column-zero identification uses the unit-normalized ordinary degree-zero
singleton comparison explicitly.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject SpectralSequenceDataCore

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- The canonical shift calculation on the horizontal axis is the identity calculation.
This uses the actual zero-shift coherence, not an assumed equality of page comparisons. -/
theorem singleFunctorCompHomologyFunctorShiftIsoOfEq_horizontal
    (Φ : Plus C ⥤ Plus D) [Φ.CommShift ℤ] (p : ℤ) :
    singleFunctorCompHomologyFunctorShiftIsoOfEq Φ p 0 p (add_zero p) =
      Iso.refl (singleFunctor C 0 ⋙ Φ ⋙ homologyFunctor D p) := by
  ext A
  dsimp only [singleFunctorCompHomologyFunctorShiftIsoOfEq]
  simp only [singleFunctorCompHomologyFunctorShiftIsoOfEq, neg_zero, Iso.trans_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    SingleFunctors.shiftIso_zero_inv_app, Functor.commShiftIso_zero,
    Functor.CommShift.isoZero_hom_app, Functor.shiftIso_zero_hom_app,
    Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id,
    Category.comp_id, Category.id_comp, Iso.refl_hom, NatTrans.id_app]

/-- The horizontal-axis calculation in a nonnegative ordinary derived degree. -/
theorem singleFunctorCompHomologyFunctorShiftIso_horizontal
    (Φ : Plus C ⥤ Plus D) [Φ.CommShift ℤ] (p : ℕ) :
    singleFunctorCompHomologyFunctorShiftIso Φ (p : ℤ) 0 =
      Iso.refl (singleFunctor C 0 ⋙ Φ ⋙ homologyFunctor D (p : ℤ)) :=
  singleFunctorCompHomologyFunctorShiftIsoOfEq_horizontal Φ (p : ℤ)

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The native connective `[0, top)` abutment identifies with the actual RF cohomology,
through the inverse image of the genuine degree-zero lower-truncation projection. -/
def rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).fiveTermAbutment n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) :=
  ((DerivedCategory.Plus.homologyFunctor D n).mapIso
    (F.rightDerivedFunctorPlus.mapIso
      (asIso (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ 0).app K)))).symm

/-- The actual interval inclusion `[a,b) ⟶ [a,top)` is RF applied to the upper-truncation
inclusion followed under the same lower truncation. -/
theorem rightDerivedFunctorPlusSpectralObject_intervalInclusion
    (K : DerivedCategory.Plus C) (n a b : ℤ) (hab : a ≤ b) :
    ((F.rightDerivedFunctorPlusSpectralObject K).H n).map
        (twoδ₂Toδ₁
          (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))
          (homOfLE (show (b : EInt) ≤ ⊤ from le_top))
          (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) (Subsingleton.elim _ _)) =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE a).map
            (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι b).app K))) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  change (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map
        (((t.eTruncLT.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) ◫
          t.eTruncGE.map (𝟙 (a : EInt))).app K)) = _
  simp only [Functor.map_id, NatTrans.hcomp_app, NatTrans.id_app,
    t.eTruncLT_map_eq_truncLTι, t.eTruncGE_obj_coe, Category.id_comp, Category.comp_id]

/-- The actual interval restriction `[a,top) ⟶ [b,top)` is the corresponding canonical
lower-truncation transition under RF and cohomology. -/
theorem rightDerivedFunctorPlusSpectralObject_intervalRestriction
    (K : DerivedCategory.Plus C) (n a b : ℤ) (hab : a ≤ b) :
    ((F.rightDerivedFunctorPlusSpectralObject K).H n).map
        (twoδ₁Toδ₀
          (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))
          (homOfLE (show (b : EInt) ≤ ⊤ from le_top))
          (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) (Subsingleton.elim _ _)) =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncGEOfLE a b hab).app K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  have hGE : t.eTruncGE.map
      (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab)) =
        t.natTransTruncGEOfLE a b hab := rfl
  change (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map
        ((t.eTruncLT.map (𝟙 (⊤ : EInt)) ◫
          t.eTruncGE.map
            (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))).app K)) = _
  simp only [Functor.map_id, NatTrans.hcomp_app, NatTrans.id_app, t.eTruncLT_obj_top,
    hGE, Category.id_comp, Category.comp_id]

/-- The horizontal E₂ identification uses the native horizontal page presentation,
the canonical singleton, and the same ordinary degree-`n` derived comparison. -/
theorem rightDerivedFunctorPlusSpectralSequenceE2Iso_horizontal
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0 =
      (F.rightDerivedFunctorPlusSpectralObject K).fiveTermHorizontalPageIso n ≪≫
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
          (F.rightDerivedFunctorPlus.mapIso
            ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor 0).app K)) ≪≫
        (F.rightDerivedFunctorPlusSingleIso n).app
          ((DerivedCategory.Plus.homologyFunctor C 0).obj K) := by
  have hI : F.rightDerivedFunctorPlusSpectralSequenceE2IntervalIso K (n : ℤ) 0 =
      (F.rightDerivedFunctorPlusSpectralObject K).fiveTermHorizontalPageIso n := rfl
  have hs := DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso_horizontal
    F.rightDerivedFunctorPlus n
  simp only [rightDerivedFunctorPlusSpectralSequenceE2Iso,
    rightDerivedFunctorPlusSpectralSequenceIntervalDerivedIso, hI, hs]
  apply Iso.ext
  simp [Category.assoc]

/-- The connective horizontal truncation morphism is the actual horizontal edge of the
same native RF-truncation sequence, conjugated by its E₂ and total identifications. -/
theorem rightDerivedFunctorPlusHorizontalEdge_eq_spectralSequenceEdge
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusHorizontalEdge n K =
      (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0).inv ≫
        (F.rightDerivedFunctorPlusSpectralObject K).fiveTermHorizontalEdge n ≫
          (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).hom := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let X := F.rightDerivedFunctorPlusSpectralObject K
  let s := (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor 0).app K
  let e := (F.rightDerivedFunctorPlusSingleIso n).app
    ((DerivedCategory.Plus.homologyFunctor C 0).obj K)
  have hEdge : X.fiveTermHorizontalEdge n =
      (X.fiveTermHorizontalPageIso n).hom ≫ P.map ((t.truncGE 0).map ((t.truncLTι 1).app K)) := by
    exact congrArg (fun f => (X.fiveTermHorizontalPageIso n).hom ≫ f)
      (F.rightDerivedFunctorPlusSpectralObject_intervalInclusion K n 0 1 (by omega))
  have hTotal : (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).hom =
      P.map (inv ((t.truncGEπ 0).app K)) := rfl
  rw [F.rightDerivedFunctorPlusSpectralSequenceE2Iso_horizontal K n, hEdge, hTotal]
  simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  change e.inv ≫ P.map (DerivedCategory.Plus.singleH0Inclusion K) =
    e.inv ≫ P.map s.inv ≫ P.map ((t.truncGE 0).map ((t.truncLTι 1).app K)) ≫
      P.map (inv ((t.truncGEπ 0).app K))
  simpa only [P.map_comp, Category.assoc] using
    congrArg (fun f => e.inv ≫ f)
      (P.congr_map (DerivedCategory.Plus.singleH0Inclusion_eq_interval K))

/-- Naturality of the actual horizontal page-two edge, using the same sequence's native
page map and the actual RF map on its connective total object. -/
@[reassoc]
theorem rightDerivedFunctorPlusSpectralSequenceHorizontalEdge_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f ((n : ℤ), 0) ≫
        (F.rightDerivedFunctorPlusSpectralObject L).fiveTermHorizontalEdge n ≫
          (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso L n).hom =
      (F.rightDerivedFunctorPlusSpectralObject K).fiveTermHorizontalEdge n ≫
        (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).hom ≫
          (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
            (F.rightDerivedFunctorPlus.map f) := by
  let eK := F.rightDerivedFunctorPlusSpectralSequenceE2Iso K n 0
  let eL := F.rightDerivedFunctorPlusSpectralSequenceE2Iso L n 0
  have hK : eK.hom ≫ F.rightDerivedFunctorPlusHorizontalEdge n K =
      (F.rightDerivedFunctorPlusSpectralObject K).fiveTermHorizontalEdge n ≫
        (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).hom := by
    rw [F.rightDerivedFunctorPlusHorizontalEdge_eq_spectralSequenceEdge n K]
    exact eK.hom_inv_id_assoc _
  have hL : eL.hom ≫ F.rightDerivedFunctorPlusHorizontalEdge n L =
      (F.rightDerivedFunctorPlusSpectralObject L).fiveTermHorizontalEdge n ≫
        (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso L n).hom := by
    rw [F.rightDerivedFunctorPlusHorizontalEdge_eq_spectralSequenceEdge n L]
    exact eL.hom_inv_id_assoc _
  calc
    _ = (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f ((n : ℤ), 0) ≫
        (eL.hom ≫ F.rightDerivedFunctorPlusHorizontalEdge n L) := by rw [hL]
    _ = eK.hom ≫ ((F.rightDerived n).map
        ((DerivedCategory.Plus.homologyFunctor C 0).map f) ≫
          F.rightDerivedFunctorPlusHorizontalEdge n L) := by
      rw [← Category.assoc, F.rightDerivedFunctorPlusSpectralSequenceE2Iso_naturality f n 0,
        Category.assoc]
    _ = eK.hom ≫ (F.rightDerivedFunctorPlusHorizontalEdge n K ≫
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map (F.rightDerivedFunctorPlus.map f)) :=
      congrArg (fun g => eK.hom ≫ g)
        (F.rightDerivedFunctorPlusHorizontalEdge_naturality n f)
    _ = _ := by rw [← Category.assoc, hK, Category.assoc]

/-- The native tail comparison retains the actual RF image of the upper-truncation
inclusion in every nonnegative total degree. -/
theorem rightDerivedFunctorPlusSpectralSequenceTailIso_hom
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    ((F.rightDerivedFunctorPlusSpectralObject K).cohomologicalTailIso n).hom =
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE (n : ℤ)).map
            (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι ((n : ℤ) + 1)).app K))) :=
  F.rightDerivedFunctorPlusSpectralObject_intervalInclusion K n n ((n : ℤ) + 1) (by omega)

/-- The earned singleton-to-truncation comparison factors through the same actual
length-one interval and native tail isomorphism used by the vertical spectral edge. -/
theorem rightDerivedFunctorPlusSingleToTruncGEHomologyIso_eq_tail
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K =
      ((DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
        (F.rightDerivedFunctorPlus.mapIso
          ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (n : ℤ)).app K))).symm ≪≫
        (F.rightDerivedFunctorPlusSpectralObject K).cohomologicalTailIso n := by
  apply Iso.ext
  rw [F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso_hom,
    Iso.trans_hom, F.rightDerivedFunctorPlusSpectralSequenceTailIso_hom K n]
  rw [DerivedCategory.Plus.homologyToTruncGE_app,
    F.rightDerivedFunctorPlus.map_comp, (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map_comp]

/-- Restriction from the connective interval after the original projection is exactly
the RF image of the original degree-`n` lower-truncation projection. -/
@[reassoc]
theorem rightDerivedFunctorPlusSpectralSequence_restriction_comp_projection
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).inv ≫
      ((F.rightDerivedFunctorPlusSpectralObject K).H (n : ℤ)).map
        (twoδ₁Toδ₀
          (homOfLE (show (0 : EInt) ≤ ((n : ℤ) : EInt) by simp))
          (homOfLE (show ((n : ℤ) : EInt) ≤ ⊤ from le_top))
          (homOfLE (show (0 : EInt) ≤ ⊤ from le_top)) (Subsingleton.elim _ _)) =
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  rw [F.rightDerivedFunctorPlusSpectralObject_intervalRestriction K n 0 n (by omega)]
  change P.map ((t.truncGEπ 0).app K) ≫
    P.map ((t.natTransTruncGEOfLE 0 n (by omega)).app K) = P.map ((t.truncGEπ n).app K)
  exact (P.map_comp _ _).symm.trans
    (P.congr_map (t.π_natTransTruncGEOfLE_app 0 n (by omega) K))

section UnitNormalizedColumn

variable [PreservesFiniteLimits F]

/-- The column-zero E₂ identification for the same sequence, explicitly normalized by
the actual derived unit. Equality with the bare all-degree SingleIso0 identification is
a separate compatibility theorem. -/
def rightDerivedFunctorPlusSpectralSequenceE2UnitZeroIso
    (K : DerivedCategory.Plus C) (q : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (0, q) ≅
      (F.rightDerived 0).obj ((DerivedCategory.Plus.homologyFunctor C q).obj K) :=
  F.rightDerivedFunctorPlusSpectralSequenceE2SingleIso K 0 q ≪≫
    (F.rightDerivedFunctorPlusSingleZeroIso).app
      ((DerivedCategory.Plus.homologyFunctor C q).obj K)

/-- The actual length-one interval calculation, normalized by the native derived unit
in degree zero and by the canonical single-degree shift comparison. -/
def rightDerivedFunctorPlusSpectralSequenceVerticalIntervalIso (n : ℤ) :
    DerivedCategory.Plus.TStructure.t.truncGELT n (n + 1) ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  isoWhiskerRight (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor n)
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n) ≪≫
    associator _ _ _ ≪≫
      isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor C n)
        (associator (DerivedCategory.Plus.singleFunctor C n) F.rightDerivedFunctorPlus
          (DerivedCategory.Plus.homologyFunctor D n)).symm ≪≫
        isoWhiskerLeft (DerivedCategory.Plus.homologyFunctor C n)
          (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n)

/-- The column-zero E₂ axis of the same sequence, with the actual-unit normalization
used by the vertical truncation construction. No bare-zero compatibility is presumed. -/
def rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    ((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (0, (n : ℤ)) ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj K) :=
  (F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalPageIso n ≪≫
    (F.rightDerivedFunctorPlusSpectralSequenceVerticalIntervalIso n).app K

/-- The vertical-axis identification is the explicitly unit-normalized E₂ degree-zero
calculation followed by the ordinary degree-zero identification with `F`. -/
theorem rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso_eq_unitZeroIso
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n =
      F.rightDerivedFunctorPlusSpectralSequenceE2UnitZeroIso K n ≪≫
        (F.rightDerivedZeroIsoSelf).app
          ((DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj K) := by
  apply Iso.ext
  simp [rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso,
    rightDerivedFunctorPlusSpectralSequenceVerticalIntervalIso,
    rightDerivedFunctorPlusSpectralSequenceE2UnitZeroIso,
    rightDerivedFunctorPlusSpectralSequenceE2SingleIso,
    rightDerivedFunctorPlusSpectralSequenceE2IntervalIso, cohomologicalVerticalPageIso,
    rightDerivedFunctorPlusSingleHomologyIsoSelf, rightDerivedFunctorPlusSingleHomologyIsoZero,
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso, zero_add, Category.assoc]

/-- The unit-normalized vertical axis uses the actual native first-page presentation,
followed by the canonical interval singleton and its actual degree-zero comparison. -/
theorem rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso_hom
    (K : DerivedCategory.Plus C) [K.IsGE 0] (n : ℕ) :
    (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n).hom =
      ((F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalPageIso n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (F.rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (n : ℤ)).hom.app K)) ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app
          ((DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj K) := by
  simp [rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso,
    rightDerivedFunctorPlusSpectralSequenceVerticalIntervalIso, Category.assoc]

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The literal interval presentation on the column-zero axis is natural for the
actual native page map, in the total degree `n`. -/
@[reassoc]
theorem rightDerivedFunctorPlusSpectralSequenceVerticalPageIso_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, (n : ℤ)) ≫
        ((F.rightDerivedFunctorPlusSpectralObject L).cohomologicalVerticalPageIso n).hom =
      ((F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalPageIso n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (F.rightDerivedFunctorPlus.map
            (((DerivedCategory.Plus.TStructure.t (C := C)).truncGELT (n : ℤ) ((n : ℤ) + 1)).map f)) := by
  simpa only [rightDerivedFunctorPlusSpectralSequencePageMap, cohomologicalVerticalPageIso,
    Hom.spectralSequencePageMap, Hom.pageMap] using
    Hom.pageMapComponent_spectralSequenceFirstPageXIso_hom
      (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f) coreE₂Cohomological
      (0, (n : ℤ)) n ((n : ℤ) + 1) (by simp) (by simp)
      ((n : ℤ) - 1) n ((n : ℤ) + 1) (by simp) (by omega) rfl

/-- The explicitly unit-normalized column-zero identification preserves the same
spectral sequence's actual native page map. -/
@[reassoc]
theorem rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, (n : ℤ)) ≫
        (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso L n).hom =
      (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n).hom ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map f) := by
  dsimp only [rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso, Iso.trans_hom]
  rw [← Category.assoc, F.rightDerivedFunctorPlusSpectralSequenceVerticalPageIso_naturality n f,
    Category.assoc, (F.rightDerivedFunctorPlusSpectralSequenceVerticalIntervalIso n).hom.naturality f,
    ← Category.assoc]

/-- The vertical truncation morphism is the vertical edge of the same native sequence,
with the explicitly unit-normalized E₂ axis and the actual connective total projection. -/
theorem rightDerivedFunctorPlusVerticalEdge_eq_spectralSequenceEdge
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusVerticalEdge n K =
      (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).inv ≫
        (F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalEdge n ≫
          (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n).hom := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let X := F.rightDerivedFunctorPlusSpectralObject K
  let s := (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (n : ℤ)).app K
  let e := (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).app
    ((DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj K)
  rw [F.rightDerivedFunctorPlusVerticalEdge_eq,
    F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso_eq_tail K n,
    F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso_hom K n]
  simp only [cohomologicalVerticalEdge, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [F.rightDerivedFunctorPlusSpectralSequence_restriction_comp_projection_assoc K n]

/-- Naturality of the actual vertical page-two edge under the same native page map,
after identifying its source with the actual RF cohomology. -/
@[reassoc]
theorem rightDerivedFunctorPlusSpectralSequenceVerticalEdge_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map (F.rightDerivedFunctorPlus.map f) ≫
        (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso L n).inv ≫
          (F.rightDerivedFunctorPlusSpectralObject L).cohomologicalVerticalEdge n =
      (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).inv ≫
        (F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalEdge n ≫
          (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, (n : ℤ)) := by
  apply (cancel_mono (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso L n).hom).1
  calc
    _ = (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalEdge n L := by
      rw [Category.assoc, Category.assoc,
        ← F.rightDerivedFunctorPlusVerticalEdge_eq_spectralSequenceEdge n L]
    _ = F.rightDerivedFunctorPlusVerticalEdge n K ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map f) :=
      F.rightDerivedFunctorPlusVerticalEdge_naturality n f
    _ = (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).inv ≫
        (F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalEdge n ≫
          ((F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n).hom ≫
            F.map ((DerivedCategory.Plus.homologyFunctor C (n : ℤ)).map f)) := by
      rw [F.rightDerivedFunctorPlusVerticalEdge_eq_spectralSequenceEdge n K, Category.assoc]
    _ = _ := by
      rw [← F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso_naturality n f,
        ← Category.assoc, ← Category.assoc]

end UnitNormalizedColumn

end CategoryTheory.Functor
