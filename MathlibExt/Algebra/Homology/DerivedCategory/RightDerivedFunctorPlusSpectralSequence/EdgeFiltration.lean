/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.Edges
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusConvergence

/-!
# The actual filtration maps of the right-derived truncation edges

In total degree `n`, the decreasing filtration uses the restriction cut `n-p+1`.
For a connective object the horizontal edge has image `Fⁿ`, and the vertical
truncation edge has kernel `F¹`. The maps below record the actual image inclusion
and cokernel projection squares, with the original RF cohomology as total object.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The existing associated-graded map preserves the literal cokernel projections
of the actual restriction-kernel filtration. -/
@[reassoc]
theorem rightDerivedFunctorPlusGradedMap_π
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n p : ℤ) :
    cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
        (show p ≤ p + 1 by omega))) ≫ F.rightDerivedFunctorPlusGradedMap f n p =
      F.rightDerivedFunctorPlusFiltrationMap f n p ≫
        cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone L n
          (show p ≤ p + 1 by omega))) := by
  have hcut : n - (p + 1) + 1 = n - p := by omega
  simpa [rightDerivedFunctorPlusGradedMap, rightDerivedFunctorPlusFiltrationMap,
    rightDerivedFunctorPlusGraded, rightDerivedFunctorPlusFiltration,
    stableIntervalKernelGraded, hcut] using
    (F.rightDerivedFunctorPlusSpectralObjectFunctor.map f).stableIntervalKernelGradedMap_π
      n (show ((n - p : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) by simp)

/-- The actual endpoint step map is RF applied to the original upper-truncation inclusion. -/
theorem rightDerivedFunctorPlusSpectralObject_stepToAbutment
    (K : DerivedCategory.Plus C) (n a : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStepToAbutment n (a : EInt) =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι a).app K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  change (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map
        ((t.eTruncLT.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) ◫
          t.eTruncGE.map (𝟙 (⊥ : EInt))).app K)) = _
  simp only [Functor.map_id, NatTrans.hcomp_app, NatTrans.id_app,
    t.eTruncLT_map_eq_truncLTι, t.eTruncGE_obj_bot, Functor.id_map,
    Category.id_comp, Category.comp_id]

/-- The actual endpoint restriction is RF applied to the original lower-truncation projection. -/
theorem rightDerivedFunctorPlusSpectralObject_abutmentRestriction
    (K : DerivedCategory.Plus C) (n a : ℤ) :
    (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalAbutmentRestriction n (a : EInt) =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ a).app K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  have hGE : t.eTruncGE.map
      (homOfLE (show (⊥ : EInt) ≤ (a : EInt) from bot_le)) = t.truncGEπ a := rfl
  change (DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map
        ((t.eTruncLT.map (𝟙 (⊤ : EInt)) ◫
          t.eTruncGE.map (homOfLE (show (⊥ : EInt) ≤ (a : EInt) from bot_le))).app K)) = _
  simp only [Functor.map_id, NatTrans.hcomp_app, NatTrans.id_app,
    t.eTruncLT_obj_top, hGE, Category.id_comp, Category.comp_id]

/-- The horizontal source is the actual first endpoint step, using the canonical
connective singleton-to-upper-truncation comparison. -/
def rightDerivedFunctorPlusHorizontalStepIso
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerived n).obj ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ≅
      (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStep n (1 : EInt) :=
  ((F.rightDerivedFunctorPlusSingleIso n).app
      ((DerivedCategory.Plus.homologyFunctor C 0).obj K)).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
      (F.rightDerivedFunctorPlus.mapIso (DerivedCategory.Plus.singleH0TruncLEIso K))

/-- The horizontal edge is the actual endpoint step inclusion under its canonical source iso. -/
theorem rightDerivedFunctorPlusHorizontalEdge_eq_step
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusHorizontalEdge n K =
      (F.rightDerivedFunctorPlusHorizontalStepIso n K).hom ≫
        (F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStepToAbutment n (1 : EInt) := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let e := (F.rightDerivedFunctorPlusSingleIso n).app
    ((DerivedCategory.Plus.homologyFunctor C 0).obj K)
  rw [F.rightDerivedFunctorPlusSpectralObject_stepToAbutment K n 1]
  change e.inv ≫ P.map (DerivedCategory.Plus.singleH0Inclusion K) =
    (e.inv ≫ P.map (DerivedCategory.Plus.singleH0TruncLEIso K).hom) ≫
      P.map (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι 1).app K)
  rw [DerivedCategory.Plus.singleH0Inclusion, P.map_comp, Category.assoc]

/-- The horizontal edge has the actual `Fⁿ` image in the decreasing RF cohomology filtration. -/
theorem rightDerivedFunctorPlusHorizontalEdge_image
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    imageSubobject (F.rightDerivedFunctorPlusHorizontalEdge n K) =
      F.rightDerivedFunctorPlusFiltration K n n := by
  rw [F.rightDerivedFunctorPlusHorizontalEdge_eq_step n K]
  simpa only [rightDerivedFunctorPlusFiltration, sub_self, zero_add] using
    (imageSubobject_iso_comp (F.rightDerivedFunctorPlusHorizontalStepIso n K).hom
      ((F.rightDerivedFunctorPlusSpectralObject K).stableIntervalStepToAbutment n (1 : EInt))).trans
      ((F.rightDerivedFunctorPlusSpectralObject K).stableIntervalImage_eq_kernel n (1 : EInt))

/-- The canonical horizontal image factor, into the actual filtration subobject. -/
def rightDerivedFunctorPlusHorizontalToFiltration
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerived n).obj ((DerivedCategory.Plus.homologyFunctor C 0).obj K) ⟶
      (F.rightDerivedFunctorPlusFiltration K n n : D) :=
  factorThruImageSubobject (F.rightDerivedFunctorPlusHorizontalEdge n K) ≫
    (Subobject.isoOfEq _ _ (F.rightDerivedFunctorPlusHorizontalEdge_image n K)).hom

/-- The horizontal image factor preserves its actual inclusion into RF cohomology. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalToFiltration_arrow
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusHorizontalToFiltration n K ≫
        (F.rightDerivedFunctorPlusFiltration K n n).arrow =
      F.rightDerivedFunctorPlusHorizontalEdge n K := by
  dsimp only [rightDerivedFunctorPlusHorizontalToFiltration, Subobject.isoOfEq]
  rw [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]

instance rightDerivedFunctorPlusHorizontalToFiltration_epi
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    Epi (F.rightDerivedFunctorPlusHorizontalToFiltration n K) := by
  dsimp only [rightDerivedFunctorPlusHorizontalToFiltration]
  infer_instance

/-- The actual horizontal image factor is natural for the existing filtration map. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalToFiltration_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    (F.rightDerived n).map ((DerivedCategory.Plus.homologyFunctor C 0).map f) ≫
        F.rightDerivedFunctorPlusHorizontalToFiltration n L =
      F.rightDerivedFunctorPlusHorizontalToFiltration n K ≫
        F.rightDerivedFunctorPlusFiltrationMap f n n := by
  apply (cancel_mono (F.rightDerivedFunctorPlusFiltration L n n).arrow).1
  simp only [Category.assoc, F.rightDerivedFunctorPlusHorizontalToFiltration_arrow,
    F.rightDerivedFunctorPlusHorizontalToFiltration_arrow_assoc,
    F.rightDerivedFunctorPlusFiltrationMap_arrow]
  exact F.rightDerivedFunctorPlusHorizontalEdge_naturality n f

/-- For a connective object the horizontal associated graded includes in the actual total
cohomology, because its next filtration step is zero. -/
def rightDerivedFunctorPlusHorizontalGradedToTotal
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusGraded K n n ⟶
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj (F.rightDerivedFunctorPlus.obj K) :=
  cokernel.desc
    (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
      (show (n : ℤ) ≤ (n : ℤ) + 1 by omega)))
    (F.rightDerivedFunctorPlusFiltration K n n).arrow (by
      have hbot : F.rightDerivedFunctorPlusFiltration K n ((n : ℤ) + 1) = ⊥ := by
        simpa only [sub_zero] using F.rightDerivedFunctorPlusFiltration_upperEndpoint K 0 n
      rw [Subobject.ofLE_arrow, hbot, Subobject.bot_arrow])

/-- The horizontal graded map retains the literal cokernel projection and filtration inclusion. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalGradedToTotal_π
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
        (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))) ≫
      F.rightDerivedFunctorPlusHorizontalGradedToTotal n K =
        (F.rightDerivedFunctorPlusFiltration K n n).arrow :=
  cokernel.π_desc _ _ _

/-- The actual horizontal graded inclusion is natural for the existing graded map. -/
@[reassoc]
theorem rightDerivedFunctorPlusHorizontalGradedToTotal_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    F.rightDerivedFunctorPlusGradedMap f n n ≫
        F.rightDerivedFunctorPlusHorizontalGradedToTotal n L =
      F.rightDerivedFunctorPlusHorizontalGradedToTotal n K ≫
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map (F.rightDerivedFunctorPlus.map f) := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _
    (F.rightDerivedFunctorPlusFiltration_antitone K n
      (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))))).1
  simp only [Category.assoc, F.rightDerivedFunctorPlusGradedMap_π_assoc,
    F.rightDerivedFunctorPlusHorizontalGradedToTotal_π,
    F.rightDerivedFunctorPlusHorizontalGradedToTotal_π_assoc,
    F.rightDerivedFunctorPlusFiltrationMap_arrow]

/-- The actual horizontal edge factors through the canonical graded projection and
its literal inclusion into the original total cohomology. -/
theorem rightDerivedFunctorPlusHorizontalEdge_eq_gradedFactor
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusHorizontalEdge n K =
      F.rightDerivedFunctorPlusHorizontalToFiltration n K ≫
        cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
          (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))) ≫
        F.rightDerivedFunctorPlusHorizontalGradedToTotal n K := by
  rw [F.rightDerivedFunctorPlusHorizontalGradedToTotal_π,
    F.rightDerivedFunctorPlusHorizontalToFiltration_arrow]

/-- Filtration degree one is the kernel of the actual degree-`n` lower projection. -/
theorem rightDerivedFunctorPlusFiltration_one
    (n : ℤ) (K : DerivedCategory.Plus C) :
    F.rightDerivedFunctorPlusFiltration K n 1 =
      kernelSubobject ((DerivedCategory.Plus.homologyFunctor D n).map
        ((F.rightDerivedFunctorPlusVerticalTruncation n).app K)) := by
  simp only [rightDerivedFunctorPlusFiltration, sub_add_cancel,
    stableIntervalKernelFiltration, F.rightDerivedFunctorPlusSpectralObject_abutmentRestriction K n n,
    F.rightDerivedFunctorPlusVerticalTruncation_app]

instance rightDerivedFunctorPlusFiltration_zero_arrow_isIso
    (n : ℤ) (K : DerivedCategory.Plus C) :
    IsIso (F.rightDerivedFunctorPlusFiltration K n 0).arrow := by
  rw [F.rightDerivedFunctorPlusFiltration_zero K n]
  infer_instance

section UnitNormalizedVertical

variable [PreservesFiniteLimits F]

/-- The actual unit-normalized vertical truncation edge has kernel `F¹`. -/
theorem rightDerivedFunctorPlusVerticalEdge_kernel
    (n : ℤ) (K : DerivedCategory.Plus C) :
    kernelSubobject (F.rightDerivedFunctorPlusVerticalEdge n K) =
      F.rightDerivedFunctorPlusFiltration K n 1 := by
  rw [F.rightDerivedFunctorPlusVerticalEdge_eq]
  rw [kernelSubobject_comp_mono]
  exact (F.rightDerivedFunctorPlusFiltration_one n K).symm

/-- The actual quotient from RF cohomology to its zeroth associated graded. -/
def rightDerivedFunctorPlusVerticalTotalToGraded
    (n : ℤ) (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      F.rightDerivedFunctorPlusGraded K n 0 :=
  inv (F.rightDerivedFunctorPlusFiltration K n 0).arrow ≫
    cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
      (show (0 : ℤ) ≤ 0 + 1 by omega)))

/-- The vertical edge descends through the actual quotient by its restriction kernel. -/
def rightDerivedFunctorPlusVerticalGradedToValue
    (n : ℤ) (K : DerivedCategory.Plus C) :
    F.rightDerivedFunctorPlusGraded K n 0 ⟶
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj K) :=
  cokernel.desc
    (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
      (show (0 : ℤ) ≤ 0 + 1 by omega)))
    ((F.rightDerivedFunctorPlusFiltration K n 0).arrow ≫
      F.rightDerivedFunctorPlusVerticalEdge n K) (by
        rw [← Category.assoc, Subobject.ofLE_arrow,
          ← F.rightDerivedFunctorPlusVerticalEdge_kernel n K]
        exact kernelSubobject_arrow_comp _)

/-- The vertical graded map retains the literal cokernel projection and the actual edge. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalGradedToValue_π
    (n : ℤ) (K : DerivedCategory.Plus C) :
    cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
        (show (0 : ℤ) ≤ 0 + 1 by omega))) ≫
      F.rightDerivedFunctorPlusVerticalGradedToValue n K =
        (F.rightDerivedFunctorPlusFiltration K n 0).arrow ≫
          F.rightDerivedFunctorPlusVerticalEdge n K :=
  cokernel.π_desc _ _ _

/-- The actual vertical quotient is natural for the existing total and graded maps. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalTotalToGraded_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalTotalToGraded n L =
      F.rightDerivedFunctorPlusVerticalTotalToGraded n K ≫
        F.rightDerivedFunctorPlusGradedMap f n 0 := by
  apply (cancel_epi (F.rightDerivedFunctorPlusFiltration K n 0).arrow).1
  simp only [rightDerivedFunctorPlusVerticalTotalToGraded, Category.assoc,
    IsIso.hom_inv_id_assoc]
  rw [← F.rightDerivedFunctorPlusFiltrationMap_arrow_assoc f n 0]
  simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using
    (F.rightDerivedFunctorPlusGradedMap_π f n 0).symm

/-- The actual vertical graded morphism is natural for the existing graded map and
the underived map on retained cohomology. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalGradedToValue_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    F.rightDerivedFunctorPlusGradedMap f n 0 ≫
        F.rightDerivedFunctorPlusVerticalGradedToValue n L =
      F.rightDerivedFunctorPlusVerticalGradedToValue n K ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C n).map f) := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _
    (F.rightDerivedFunctorPlusFiltration_antitone K n
      (show (0 : ℤ) ≤ 0 + 1 by omega))))).1
  simp only [Category.assoc, F.rightDerivedFunctorPlusGradedMap_π_assoc,
    F.rightDerivedFunctorPlusVerticalGradedToValue_π,
    F.rightDerivedFunctorPlusVerticalGradedToValue_π_assoc,
    F.rightDerivedFunctorPlusFiltrationMap_arrow_assoc,
    F.rightDerivedFunctorPlusVerticalEdge_naturality]

/-- The actual vertical edge factors through the literal quotient by `F¹`. -/
theorem rightDerivedFunctorPlusVerticalEdge_eq_gradedFactor
    (n : ℤ) (K : DerivedCategory.Plus C) :
    F.rightDerivedFunctorPlusVerticalEdge n K =
      F.rightDerivedFunctorPlusVerticalTotalToGraded n K ≫
        F.rightDerivedFunctorPlusVerticalGradedToValue n K := by
  simp only [rightDerivedFunctorPlusVerticalTotalToGraded, Category.assoc,
    F.rightDerivedFunctorPlusVerticalGradedToValue_π, IsIso.inv_hom_id_assoc]

/-- The vertical associated graded maps to the same native page-two column,
through the explicitly unit-normalized axis identification. -/
def rightDerivedFunctorPlusVerticalGradedToPageTwo
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    F.rightDerivedFunctorPlusGraded K n 0 ⟶
      ((F.rightDerivedFunctorPlusSpectralSequence K).page 2).X (0, (n : ℤ)) :=
  F.rightDerivedFunctorPlusVerticalGradedToValue n K ≫
    (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n).inv

/-- The literal vertical quotient square commutes with the actual native page-two
edge, before imposing any further stable-page projection identification. -/
theorem rightDerivedFunctorPlusSpectralSequenceVerticalEdge_eq_gradedFactor
    (n : ℕ) (K : DerivedCategory.Plus C) [K.IsGE 0] :
    (F.rightDerivedFunctorPlusSpectralSequenceConnectiveTotalIso K n).inv ≫
        (F.rightDerivedFunctorPlusSpectralObject K).cohomologicalVerticalEdge n =
      F.rightDerivedFunctorPlusVerticalTotalToGraded n K ≫
        F.rightDerivedFunctorPlusVerticalGradedToPageTwo n K := by
  apply (cancel_mono (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso K n).hom).1
  simp only [rightDerivedFunctorPlusVerticalGradedToPageTwo, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← F.rightDerivedFunctorPlusVerticalEdge_eq_spectralSequenceEdge n K,
    F.rightDerivedFunctorPlusVerticalEdge_eq_gradedFactor n K]

/-- The vertical graded-to-page-two map preserves the same sequence's native page map. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalGradedToPageTwo_naturality
    (n : ℕ) {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (f : K ⟶ L) :
    F.rightDerivedFunctorPlusGradedMap f n 0 ≫
        F.rightDerivedFunctorPlusVerticalGradedToPageTwo n L =
      F.rightDerivedFunctorPlusVerticalGradedToPageTwo n K ≫
        (F.rightDerivedFunctorPlusSpectralSequencePageMap f 2 le_rfl).f (0, (n : ℤ)) := by
  apply (cancel_mono (F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso L n).hom).1
  simp only [rightDerivedFunctorPlusVerticalGradedToPageTwo, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [F.rightDerivedFunctorPlusVerticalGradedToValue_naturality n f,
    F.rightDerivedFunctorPlusSpectralSequenceVerticalAxisIso_naturality n f,
    Iso.inv_hom_id_assoc]

end UnitNormalizedVertical

end CategoryTheory.Functor
