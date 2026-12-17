/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.SecondHypercohomologySpectralSequence
public import MathlibExt.CategoryTheory.Shift.SingleShiftPairing

meta import Lean.Elab.Tactic.Omega

/-!
# Singleton normalization for the second hypercohomology edges

The positive-shift page reader agrees with the published negative-shift
comparison. The zero row and zero column therefore retain the original
singleton readers used by the horizontal and vertical truncation maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The two directions of singleton shift give the same actual page reader. -/
theorem shiftedSingleRightDerivedIso_eq_canonical (p : ℕ) (q : ℤ) :
    shiftedSingleRightDerivedIso F p q =
      DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
        F.rightDerivedFunctorPlus (p : ℤ) q ≪≫ F.rightDerivedFunctorPlusSingleIso p := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  have h := singleShiftPairing H (DerivedCategory.Plus.singleFunctors C) (p : ℤ) q A
  simpa only [shiftedSingleRightDerivedIso, H,
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso,
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.shiftIso, Functor.ShiftSequence.leftComp,
    Category.assoc, Category.id_comp, Category.comp_id] using
      congrArg (fun m => m ≫ (F.rightDerivedFunctorPlusSingleIso p).hom.app A) h

private theorem singleFunctorShiftComparison_zero
    (Φ : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D) [Φ.CommShift ℤ] (p : ℤ) :
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
      Φ p 0 p (add_zero p) = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  simp only [DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq,
    neg_zero, SingleFunctors.shiftIso_zero, Functor.commShiftIso_zero,
    Functor.CommShift.isoZero, Functor.shiftIso_zero, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, whiskerLeft_app,
    whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
    Category.assoc, Category.id_comp, Category.comp_id]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    Functor.map_id, Category.id_comp, Category.comp_id]

/-- On the zero row, the page reader is the original unshifted singleton comparison. -/
theorem shiftedSingleRightDerivedIso_zero (p : ℕ) :
    shiftedSingleRightDerivedIso F p 0 = F.rightDerivedFunctorPlusSingleIso p := by
  simpa only [DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso, add_zero,
    singleFunctorShiftComparison_zero, Iso.refl_trans] using
      shiftedSingleRightDerivedIso_eq_canonical F p 0

/-- The zero-row page-two computation preserves the original singleton reader. -/
theorem secondHypercohomologyPageTwoIso_row_zero (K : DerivedCategory.Plus C) (p : ℕ) :
    (secondHypercohomologyPageTwoIso F K p 0).hom =
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological ((p : ℤ), 0)
        (0 : EInt) (1 : EInt) rfl rfl (p : ℤ) (by dsimp; omega)).hom ≫
      ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0).
        shift (p : ℤ)).map
        ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor 0).hom.app K) ≫
      (F.rightDerivedFunctorPlusSingleIso p).hom.app
        ((DerivedCategory.Plus.homologyFunctor C 0).obj K) := by
  simp only [secondHypercohomologyPageTwoIso, Iso.trans_hom, Functor.mapIso_hom,
    shiftedSingleRightDerivedIso_zero, add_zero]

/-- The zero-column computation preserves the diagonal and ordinary-zero readers. -/
theorem secondHypercohomologyPageTwoIso_column_zero (K : DerivedCategory.Plus C) (q : ℤ) :
    (secondHypercohomologyPageTwoIso F K 0 q).hom =
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological (0, q)
        (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)).hom ≫
      ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0).shift q).map
        ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q).hom.app K) ≫
      (F.rightDerivedFunctorPlusSingleHomologyIsoZero q).hom.app
        ((DerivedCategory.Plus.homologyFunctor C q).obj K) ≫
      (Functor.associator (DerivedCategory.Plus.singleFunctor C 0)
        F.rightDerivedFunctorPlus (DerivedCategory.Plus.homologyFunctor D 0)).hom.app
        ((DerivedCategory.Plus.homologyFunctor C q).obj K) ≫
      F.rightDerivedFunctorPlusSingleZeroIso.hom.app
        ((DerivedCategory.Plus.homologyFunctor C q).obj K) := by
  simp only [secondHypercohomologyPageTwoIso, shiftedSingleRightDerivedIso_eq_canonical,
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso, zero_add,
    F.rightDerivedFunctorPlusSingleIso_zero_eq_singleZeroIso,
    rightDerivedFunctorPlusSingleHomologyIsoZero, Iso.trans_hom, Functor.mapIso_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.assoc, Category.id_comp, Category.comp_id]

end CategoryTheory.Functor
