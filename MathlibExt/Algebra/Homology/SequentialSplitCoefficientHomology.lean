/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialSplitRlimUnits
public import MathlibExt.Algebra.Homology.ExactLimitDerivedUnitAgreement
public import MathlibExt.Algebra.Homology.ExactLimitModelHomologyValues

/-!
# Actual coefficient-limit homology values on split-bond system complexes

The original split-bond sections compute both native composed units.
Their actual inverse units and canonical homology factors identify the
two derived-order cohomology objects with their original ordinary source
complexes. The fully localized comparison has precisely the original
prolonged limit.post map under these computations.

No K-injective model or output homology chart is a hypothesis. In particular
the coefficient functor need not preserve countable products, so the
ordinary coefficient-limit map can earn an actual failure of the derived
comparison instead of an assumed isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialSplitCoefficientHomology

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
  (s : SequentialDegreeSections (InverseSystemInjectiveModels.tower I))
  (hs : ∀ (q : ℤ) (n : ℕ), s q n ≫
    ((InverseSystemInjectiveModels.tower I).map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _)

abbrev H (q : ℤ) := HomologicalComplexUpToQuasiIso.homologyFunctor D (ComplexShape.up ℤ) q

def leftIso (q : ℤ) :
    (H (D := D) q).obj ((UnboundedExactLimitCoefficientDescent.left F).obj (DerivedCategory.Q.obj I)) ≅
      (ExactLimitModelHomologyValues.leftComplex F I).homology q := by
  haveI := SequentialSplitRlimUnits.leftUnit_isIso I s hs F
  exact ((H (D := D) q).mapIso (asIso ((ExactLimitDerivedUnits.leftUnit F).app I))).symm ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).app
      (ExactLimitModelHomologyValues.leftComplex F I)

def rightIso (q : ℤ) :
    (H (D := D) q).obj ((UnboundedExactLimitCoefficientDescent.right F).obj (DerivedCategory.Q.obj I)) ≅
      (ExactLimitModelHomologyValues.rightComplex F I).homology q := by
  haveI := SequentialSplitRlimUnits.rightUnit_isIso I s hs F
  exact ((H (D := D) q).mapIso (asIso ((ExactLimitDerivedUnits.rightUnit F).app I))).symm ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).app
      (ExactLimitModelHomologyValues.rightComplex F I)

@[reassoc]
theorem comparison_value (q : ℤ) :
    (H (D := D) q).map
        ((UnboundedExactLimitCoefficientDescent.comparison F).app (DerivedCategory.Q.obj I)) ≫
        (rightIso F I s hs q).hom =
      (leftIso F I s hs q).hom ≫
        homologyMap (((ExactLimitStrictCoefficientSquare.ordinary F)
          .mapHomologicalComplex (ComplexShape.up ℤ)).app I) q := by
  haveI := SequentialSplitRlimUnits.leftUnit_isIso I s hs F
  haveI := SequentialSplitRlimUnits.rightUnit_isIso I s hs F
  apply (cancel_epi ((H (D := D) q).map ((ExactLimitDerivedUnits.leftUnit F).app I))).1
  dsimp only [leftIso, rightIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ExactLimitDerivedUnitAgreement.unit_factor, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id,
    Functor.map_id, Category.id_comp]
  exact (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality _

variable {I} {J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ}
  (t : SequentialDegreeSections (InverseSystemInjectiveModels.tower J))
  (ht : ∀ (q : ℤ) (n : ℕ), t q n ≫
    ((InverseSystemInjectiveModels.tower J).map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _)

/-- The inverse computed unit is canonical. Original cochain maps need
no compatibility with a choice of transition sections. -/
@[reassoc]
theorem leftIso_naturality (f : I ⟶ J) (q : ℤ) :
    (H (D := D) q).map ((UnboundedExactLimitCoefficientDescent.left F).map (DerivedCategory.Q.map f)) ≫
        (leftIso F J t ht q).hom = (leftIso F I s hs q).hom ≫
      homologyMap (((ExactLimitNativeDerivedComparison.leftOrdinary F)
        .mapHomologicalComplex (ComplexShape.up ℤ)).map f) q := by
  haveI := SequentialSplitRlimUnits.leftUnit_isIso I s hs F
  haveI := SequentialSplitRlimUnits.leftUnit_isIso J t ht F
  apply (cancel_epi ((H (D := D) q).map ((ExactLimitDerivedUnits.leftUnit F).app I))).1
  dsimp only [leftIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← (ExactLimitDerivedUnits.leftUnit F).naturality f, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id,
    Functor.map_id, Category.id_comp]
  exact (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality _

@[reassoc]
theorem rightIso_naturality (f : I ⟶ J) (q : ℤ) :
    (H (D := D) q).map ((UnboundedExactLimitCoefficientDescent.right F).map (DerivedCategory.Q.map f)) ≫
        (rightIso F J t ht q).hom = (rightIso F I s hs q).hom ≫
      homologyMap (((ExactLimitNativeDerivedComparison.rightOrdinary F)
        .mapHomologicalComplex (ComplexShape.up ℤ)).map f) q := by
  haveI := SequentialSplitRlimUnits.rightUnit_isIso I s hs F
  haveI := SequentialSplitRlimUnits.rightUnit_isIso J t ht F
  apply (cancel_epi ((H (D := D) q).map ((ExactLimitDerivedUnits.rightUnit F).app I))).1
  dsimp only [rightIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← (ExactLimitDerivedUnits.rightUnit F).naturality f, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id,
    Functor.map_id, Category.id_comp]
  exact (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality _

end CochainComplex.SequentialSplitCoefficientHomology
