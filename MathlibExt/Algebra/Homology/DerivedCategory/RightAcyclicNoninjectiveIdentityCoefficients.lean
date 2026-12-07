/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckAcyclicImageFiniteCohomologicalDimension
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Data.ZMod.Basic

/-!
# Right-acyclic coefficients which are genuinely noninjective

The identity functor has positive ordinary derived vanishing on every object:
the native injective resolution and identity coefficient chart compute each
positive group as the homology of the original exact resolution. This gives
acyclic-image composition with an identity second functor for an arbitrary
additive first functor, without injective preservation by that first functor.

The modulus-two abelian group is noninjective by the actual factorization
obstruction for multiplication by two on the integers. It is nevertheless
right-acyclic for the identity coefficient functor. Its actual singleton
complex is therefore computed by the bounded acyclic unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wGC uD vD wD wGD wB

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
  [IsGrothendieckAbelian.{wGD} D] [HasDerivedCategory.{wD} D]

/-- The identity's positive ordinary derived groups are computed as the native exact resolution's homology. -/
theorem positiveRightDerivedAcyclic_identity (X : D) :
    PositiveRightDerivedAcyclic (𝟭 D) X := by
  intro n
  let I : InjectiveResolution X := injectiveResolution X
  have hz : IsZero (I.cocomplex.homology (n + 1)) := by
    simpa only [HomologicalComplex.ExactAt, ShortComplex.exact_iff_isZero_homology] using
      I.cocomplex_exactAt_succ n
  let e := I.isoRightDerivedObj (𝟭 D) (n + 1) ≪≫
    (HomologicalComplex.homologyFunctor D (.up ℕ) (n + 1)).mapIso
      ((mapHomologicalComplexIdIso D (.up ℕ)).app I.cocomplex)
  exact IsZero.of_iso hz e

/-- The second identity coefficient is right-acyclic on every first-functor image, including noninjective ones. -/
theorem injectivesMapToRightAcyclic_identity_right
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
    [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
    (F : C ⥤ D) [F.Additive] : InjectivesMapToRightAcyclic F (𝟭 D) :=
  fun I _ => positiveRightDerivedAcyclic_identity (F.obj I)

/-- The actual bounded native composition map computes with identity second coefficient without first-functor injective preservation. -/
theorem grothendieck_composition_identity_right_isIso
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
    [IsGrothendieckAbelian.{wGC} C] [HasDerivedCategory.{wC} C]
    (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    IsIso ((canonicalRightDerivedCompositionMap F (𝟭 D)).app (DerivedCategory.Q.obj K)) :=
  grothendieck_composition_isIso_bounded_cochain F (𝟭 D)
    (injectivesMapToRightAcyclic_identity_right F) K b

end CategoryTheory.Functor

namespace CategoryTheory.RightAcyclicModTwo

abbrev M : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

def multiplyTwo : Z ⟶ Z := AddCommGrpCat.ofHom
  { toFun := fun x : ℤ => 2 * x
    map_zero' := by simp
    map_add' := by intro x y; exact mul_add 2 x y }

def reduceTwo : Z ⟶ M := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))

instance multiplyTwo_mono : Mono multiplyTwo :=
  (AddCommGrpCat.mono_iff_injective multiplyTwo).2 (by
    intro x y h
    change (2 : ℤ) * x = 2 * y at h
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)

/-- The genuine multiplication-by-two extension obstruction proves noninjectivity of the coefficient. -/
theorem coefficient_not_injective : ¬ Injective M := by
  intro h
  letI := h
  let g : Z ⟶ M := Injective.factorThru reduceTwo multiplyTwo
  have hg : multiplyTwo ≫ g = reduceTwo := Injective.comp_factorThru reduceTwo multiplyTwo
  have hvalue : g.hom (2 : ℤ) = (1 : ZMod 2) := by
    have hv := congrArg (fun f : Z ⟶ M => f.hom (1 : ℤ)) hg
    simpa [multiplyTwo, reduceTwo] using hv
  have hzero : g.hom (2 : ℤ) = (0 : ZMod 2) := by
    change g.hom ((2 : ℕ) • (1 : ℤ)) = 0
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact one_ne_zero (hvalue.symm.trans hzero)

variable [HasDerivedCategory.{wB} AddCommGrpCat.{0}]

/-- This actual coefficient is acyclic for the identity while failing injectivity. -/
theorem actual_acyclic_noninjective_coefficient :
    Functor.PositiveRightDerivedAcyclic (𝟭 AddCommGrpCat.{0}) M ∧ ¬ Injective M :=
  ⟨Functor.positiveRightDerivedAcyclic_identity M, coefficient_not_injective⟩

/-- The same actual noninjective singleton is computed by the existing bounded acyclic unit. -/
theorem actual_noninjective_singleton_unit_isIso :
    IsIso ((𝟭 AddCommGrpCat.{0}).canonicalTotalRightDerivedComplexUnit
      ((CochainComplex.singleFunctor AddCommGrpCat.{0} 0).obj M)) :=
  Functor.boundedRightAcyclic_cochain_unit_isIso (𝟭 AddCommGrpCat.{0}) _ ⟨0, inferInstance⟩
    (fun i => Functor.positiveRightDerivedAcyclic_identity _)

end CategoryTheory.RightAcyclicModTwo
