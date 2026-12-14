/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntKernelPhysicalRowComparison

/-!
# The original stored CE augmentation in the actual kernel-prefix E₂ page

The computed whole-page model map and existing row comparisons read E₂
as homology of the same mapped stored injective resolution. Its native
augmentation then gives the actual degree-zero page unit. The existing
ordinary reader sends this unit to the canonical right-derived unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (F : C ⥤ D) [F.Additive]
  [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

local notation "M" => F.op.mapBicomplexInt Q.bicomplex

/-- The actual new second page reads cohomology of the same mapped stored
injective resolution before the ordinary right-derived comparison. -/
def secondFamilyKernelPageTwoStoredResolutionIso (p : ℕ) (q : ℤ) :
    ((Q.secondFamilyKernelSpectralSequence F).page 2).X ((p : ℤ), q) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj
        (Q.homologyInjectiveResolution q).cocomplex).homology p := by
  let e := (SpectralSequence.pageFunctor D
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 2 (by omega)).mapIso
      (Q.secondFamilyKernelSpectralSequenceIso F).symm
  exact (HomologicalComplex.eval D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))
      ((p : ℤ), q)).mapIso e ≪≫
    M.dualResolutionTailE2HomologyResolutionIso (p : ℤ) q ≪≫
    (M.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℕ) p).mapIso
      (Q.secondFamilyNatRowInjectiveIso F q)

variable [HasInjectiveResolutions C]

/-- The existing ordinary reader factors through that same actual stored
resolution and the original opposite-homology object label. -/
theorem secondFamilyKernelPageTwoDerivedIso_eq_storedResolution (p : ℕ) (q : ℤ) :
    Q.secondFamilyKernelPageTwoDerivedIso F p q =
      Q.secondFamilyKernelPageTwoStoredResolutionIso F p q ≪≫
        ((Q.homologyInjectiveResolution q).isoRightDerivedObj F p).symm ≪≫
          (F.rightDerived p).mapIso ((A.homologyOp q).unop.symm) := by
  apply Iso.ext
  simp only [secondFamilyKernelPageTwoDerivedIso,
    secondFamilyKernelPageTwoStoredResolutionIso, secondFamilyPageTwoDerivedIso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc]

/-- The native augmentation of the same stored homology resolution gives
the actual degree-zero kernel-prefix page unit on original cohomology. -/
def secondFamilyKernelPageTwoNativeUnit (q : ℤ) :
    F.obj (A.homology q) ⟶ ((Q.secondFamilyKernelSpectralSequence F).page 2).X (0, q) :=
  (F.mapIso ((A.homologyOp q).unop)).hom ≫
    (Q.homologyInjectiveResolution q).toRightDerivedZero' F ≫
      (CochainComplex.isoHomologyπ₀
        ((F.mapHomologicalComplex (.up ℕ)).obj
          (Q.homologyInjectiveResolution q).cocomplex)).hom ≫
        (Q.secondFamilyKernelPageTwoStoredResolutionIso F 0 q).inv

/-- The same actual stored augmentation maps to the canonical ordinary
right-derived unit under the existing native second-page reader. -/
@[reassoc]
theorem secondFamilyKernelPageTwoNativeUnit_comp (q : ℤ) :
    Q.secondFamilyKernelPageTwoNativeUnit F q ≫
        (Q.secondFamilyKernelPageTwoDerivedIso F 0 q).hom =
      F.toRightDerivedZero.app (A.homology q) := by
  let I := Q.homologyInjectiveResolution q
  let e := (A.homologyOp q).unop
  let h := (CochainComplex.isoHomologyπ₀
    ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)).hom
  let χ := Q.secondFamilyKernelPageTwoStoredResolutionIso F 0 q
  let κ := I.isoRightDerivedObj F 0
  have hUnit : F.toRightDerivedZero.app (Opposite.unop (A.op.homology q)) ≫ κ.hom =
      I.toRightDerivedZero' F ≫ h :=
    Q.secondFamilyNativeUnitToHomology F q
  rw [secondFamilyKernelPageTwoNativeUnit,
    secondFamilyKernelPageTwoDerivedIso_eq_storedResolution, Iso.trans_hom, Iso.symm_hom]
  change (F.map e.hom ≫ I.toRightDerivedZero' F ≫ h ≫ χ.inv) ≫
      (χ.hom ≫ κ.inv ≫ (F.rightDerived 0).map e.inv) = _
  calc
    _ = F.map e.hom ≫ ((I.toRightDerivedZero' F ≫ h) ≫
        (κ.inv ≫ (F.rightDerived 0).map e.inv)) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = F.map e.hom ≫
        ((F.toRightDerivedZero.app (Opposite.unop (A.op.homology q)) ≫ κ.hom) ≫
          (κ.inv ≫ (F.rightDerived 0).map e.inv)) := by rw [← hUnit]
    _ = F.map e.hom ≫
        F.toRightDerivedZero.app (Opposite.unop (A.op.homology q)) ≫
          (F.rightDerived 0).map e.inv := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = F.toRightDerivedZero.app (A.homology q) ≫
        (F.rightDerived 0).map e.hom ≫ (F.rightDerived 0).map e.inv := by
      rw [← Category.assoc, F.toRightDerivedZero.naturality e.hom, Category.assoc]
    _ = F.toRightDerivedZero.app (A.homology q) := by
      rw [← Functor.map_comp, e.hom_inv_id, Functor.map_id, Category.comp_id]

end CochainComplex.InjectiveCartanEilenbergResolutionInt
