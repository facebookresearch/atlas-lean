/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ExactResolutionFunctor
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality

/-!
# Exact functorial resolutions and native opposite duality

An exact injective-resolution functor gives an exact projective-resolution
functor in the opposite category. The complex is its native opposite, and
the augmentation is the opposite of the original natural unit, followed by
the existing single-complex comparison. This preserves the actual resolution
terms, differentials, quasi-isomorphism and augmentation in degree zero.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- An exact additive projective-resolution functor with its original natural augmentation. -/
structure ExactProjectiveResolutionFunctor where
  /-- The actual nonnegative chain resolution functor. -/
  R : C ⥤ ChainComplex C ℕ
  [additive : R.Additive]
  [preservesHomology : R.PreservesHomology]
  /-- Its original natural augmentation to the degree-zero single complex. -/
  augmentation : R ⟶ ChainComplex.single₀ C
  /-- Every actual term is projective. -/
  projective : ∀ X : C, ∀ p : ℕ, Projective ((R.obj X).X p)
  /-- Every actual augmentation is a quasi-isomorphism. -/
  quasiIso : ∀ X : C, QuasiIso (augmentation.app X)

attribute [instance] ExactProjectiveResolutionFunctor.additive
  ExactProjectiveResolutionFunctor.preservesHomology

namespace ExactProjectiveResolutionFunctor

variable {C} (D : ExactProjectiveResolutionFunctor C)

/-- The native resolution with exactly the original functor's complex and augmentation. -/
def resolution (X : C) : ProjectiveResolution X where
  complex := D.R.obj X
  projective := D.projective X
  π := D.augmentation.app X
  quasiIso := D.quasiIso X

/-- The strict functor map gives a native map of the original projective resolutions. -/
def resolutionHom {X Y : C} (f : X ⟶ Y) :
    ProjectiveResolution.Hom (D.resolution X) (D.resolution Y) f where
  hom := D.R.map f
  hom_f_zero_comp_π_f_zero := by
    have h := HomologicalComplex.congr_hom (D.augmentation.naturality f) 0
    simpa only [resolution, HomologicalComplex.comp_f,
      ChainComplex.single₀_map_f_zero] using h

instance preservesFiniteLimits : PreservesFiniteLimits D.R :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance preservesFiniteColimits : PreservesFiniteColimits D.R :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end ExactProjectiveResolutionFunctor

namespace ExactInjectiveResolutionFunctor

variable {C} (D : ExactInjectiveResolutionFunctor C)

/-- The native opposite-complex functor, with the original morphisms reversed. -/
def projectiveFunctor : Cᵒᵖ ⥤ ChainComplex Cᵒᵖ ℕ :=
  D.J.op ⋙ HomologicalComplex.opFunctor C (ComplexShape.up ℕ)

instance projectiveFunctor_additive : D.projectiveFunctor.Additive := by
  dsimp only [projectiveFunctor]
  infer_instance

/-- Exactness follows from the original exact functor, the exactness of opposite
short complexes, and the native opposite-complex equivalence. -/
instance projectiveFunctor_preservesHomology : D.projectiveFunctor.PreservesHomology := by
  apply ((Functor.exact_tfae D.projectiveFunctor).out 1 3).mp
  intro T hT
  change (((T.unop.map D.J).op).map
    (HomologicalComplex.opFunctor C (ComplexShape.up ℕ))).ShortExact
  exact ((hT.unop.map D.J).op).map (HomologicalComplex.opFunctor C (ComplexShape.up ℕ))

/-- The original native opposite-resolution augmentation. -/
def projectiveAugmentation (X : Cᵒᵖ) :
    D.projectiveFunctor.obj X ⟶ (ChainComplex.single₀ Cᵒᵖ).obj X :=
  (injectiveResolutionOpProj (D.resolution X.unop)).π

/-- Its degree-zero component is the opposite of the original unit component. -/
@[simp]
theorem projectiveAugmentation_f_zero (X : Cᵒᵖ) :
    (D.projectiveAugmentation X).f 0 = ((D.unit.app X.unop).f 0).op := by
  change ((D.unit.app X.unop).f 0).op ≫ (single₀OpIso X.unop).hom.f 0 = _
  rw [single₀OpIso_hom_f_zero, Category.comp_id]

/-- The native single-complex universal property retains the original unit's naturality. -/
def projectiveAugmentationNatTrans : D.projectiveFunctor ⟶ ChainComplex.single₀ Cᵒᵖ where
  app := D.projectiveAugmentation
  naturality := by
    intro X Y f
    apply (ChainComplex.toSingle₀Equiv (D.projectiveFunctor.obj X) Y).injective
    apply Subtype.ext
    change (D.projectiveFunctor.map f).f 0 ≫ (D.projectiveAugmentation Y).f 0 =
      (D.projectiveAugmentation X).f 0 ≫ ((ChainComplex.single₀ Cᵒᵖ).map f).f 0
    rw [D.projectiveAugmentation_f_zero, D.projectiveAugmentation_f_zero,
      ChainComplex.single₀_map_f_zero]
    change ((D.unit.app Y.unop).f 0 ≫ (D.J.map f.unop).f 0).op =
      (f.unop ≫ (D.unit.app X.unop).f 0).op
    have h := HomologicalComplex.congr_hom (D.unit.naturality f.unop) 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      CochainComplex.single₀_map_f_zero] at h
    exact congrArg (fun a : Y.unop ⟶ (D.J.obj X.unop).X 0 => a.op) h.symm

/-- Native duality supplies all projectivity and quasi-isomorphism fields. -/
def toProjectiveResolutionFunctor : ExactProjectiveResolutionFunctor Cᵒᵖ where
  R := D.projectiveFunctor
  augmentation := D.projectiveAugmentationNatTrans
  projective X p := by
    change Projective (Opposite.op ((D.J.obj X.unop).X p))
    exact Injective.injective_iff_projective_op.mp (D.injective X.unop p)
  quasiIso X := (injectiveResolutionOpProj (D.resolution X.unop)).quasiIso

end ExactInjectiveResolutionFunctor

end CategoryTheory
