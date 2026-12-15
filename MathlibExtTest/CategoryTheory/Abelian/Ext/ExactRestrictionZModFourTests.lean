/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorMixedCoherence
public import MathlibExtTest.CategoryTheory.Abelian.Ext.MixedResolutionNoninvertibleZModFourTests
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Exact restriction kills a nonzero principal Ext class over ZMod(4)[X]

Restriction along the native constant-polynomial ring map is exact
and additive. It remains faithful on ordinary module morphisms.
The scalar-X principal sequence nevertheless splits after restriction:
native divX is a k-opposite-linear retraction of its image differential.
Its native extension class and the published nonzero first coefficient
Ext class therefore map to zero.

Actual target projective and injective models have genuine comparison
chain maps with native augmentation homotopies. Their mapped mixed class
is defined before readout and is zero, while its source is nonzero.
The native degree-zero identity remains nonzero. Thus exact Ext and
mixed-class transport are maps, and are not asserted to be isomorphisms.
No functor preservation of resolved objects is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite
open CochainComplex CochainComplex.HomComplex ModuleCat.RegularElement
open MathlibExtTest.RegularPrincipalResolutionZModFour
open MathlibExtTest.SpecifiedResolutionSignedZModFour
open MathlibExtTest.SpecifiedInjectiveSignedZModFour

namespace MathlibExtTest.ExactRestrictionZModFour

abbrev constants : k →+* R := Polynomial.C
abbrev restriction : ModuleCat.{0} Rᵐᵒᵖ ⥤ ModuleCat.{0} kᵐᵒᵖ :=
  ModuleCat.restrictScalars constants.op

def divXRetraction :
    restriction.obj (rightRegular.{0, 0} R) ⟶ restriction.obj (rightRegular.{0, 0} R) :=
  ModuleCat.ofHom
    { toFun u := ULift.up (op (Polynomial.divX u.down.unop))
      map_add' u v := by
        apply ULift.ext
        apply unop_injective
        change Polynomial.divX (u.down.unop + v.down.unop) =
          Polynomial.divX u.down.unop + Polynomial.divX v.down.unop
        exact Polynomial.divX_add _ _
      map_smul' c u := by
        apply ULift.ext
        apply unop_injective
        change Polynomial.divX (u.down.unop * Polynomial.C c.unop) =
          Polynomial.divX u.down.unop * Polynomial.C c.unop
        rw [mul_comm u.down.unop (Polynomial.C c.unop), Polynomial.divX_C_mul, mul_comm] }

abbrev targetSource := restriction.obj (quotient.{0, 0} R Polynomial.X)
abbrev targetCoefficient := restriction.obj M
abbrev targetProjective : ProjectiveResolution targetSource :=
  CategoryTheory.projectiveResolution targetSource
abbrev targetInjective : InjectiveResolution targetCoefficient :=
  CategoryTheory.injectiveResolution targetCoefficient

def actualComparison :
    ExactFunctorMixedComparison restriction Q nativeI targetProjective targetInjective :=
  Classical.choice (ExactFunctorMixedComparison.nonempty
    (F := restriction) (P := Q) (I := nativeI) (Q := targetProjective) (J := targetInjective))

def mappedOne := actualComparison.mapClass 1
  (MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedOne nativeI)
def mappedTwo := actualComparison.mapClass 1
  (MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedTwo nativeI)
def mappedNegative := actualComparison.mapClass 1
  (MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedNegative nativeI)

theorem restriction_additive : restriction.Additive := inferInstance
theorem restriction_preserves_finite_limits : PreservesFiniteLimits restriction := inferInstance
theorem restriction_preserves_finite_colimits : PreservesFiniteColimits restriction := inferInstance
theorem restriction_faithful_on_morphisms : restriction.Faithful := inferInstance

/-- The original nonflat coefficient is retained as the source of the restriction counterexample. -/
theorem source_coefficient_not_flat : ¬ Module.Flat Rᵐᵒᵖ k :=
  MathlibExtTest.PrincipalLeftTorExtCocycleZModFour.right_coefficient_not_flat

/-- Native divX retracts the actual restricted principal scalar-X differential. -/
theorem restricted_scalar_retraction :
    restriction.map (leftMultiplication.{0, 0} R Polynomial.X) ≫ divXRetraction =
      𝟙 (restriction.obj (rightRegular.{0, 0} R)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  apply ULift.ext
  apply unop_injective
  change Polynomial.divX (Polynomial.X * u.down.unop) = u.down.unop
  ext n
  simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

private theorem extClass_zero_of_retraction
    {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]
    {S : ShortComplex C} (hS : S.ShortExact) (r : S.X₂ ⟶ S.X₁) (hr : S.f ≫ r = 𝟙 S.X₁) :
    hS.extClass = 0 := by
  have hc : (hS.extClass.comp (Ext.mk₀ S.f) (add_zero 1)).comp
      (Ext.mk₀ r) (add_zero 1) = 0 := by
    rw [hS.extClass_comp, Ext.zero_comp]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hr, Ext.comp_mk₀_id] at hc
  exact hc

/-- The original principal extension is nonzero before exact restriction. -/
theorem source_extension_class_ne_zero :
    (sequence_shortExact.{0, 0} R Polynomial.X X_leftRegular).extClass ≠ 0 := by
  intro h
  apply eOne_ne_zero
  rw [eOne_positive]
  change (sequence_shortExact.{0, 0} R Polynomial.X X_leftRegular).extClass.comp
    (Ext.mk₀ (regularHomFrom R M (1 : k))) (add_zero 1) = 0
  rw [h, Ext.zero_comp]

/-- The k-opposite-linear divX retraction has no R-opposite-linear splitting. -/
theorem source_scalar_has_no_retraction :
    ¬ ∃ r : rightRegular.{0, 0} R ⟶ rightRegular.{0, 0} R,
      leftMultiplication.{0, 0} R Polynomial.X ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  apply source_extension_class_ne_zero
  exact extClass_zero_of_retraction
    (sequence_shortExact.{0, 0} R Polynomial.X X_leftRegular) r hr

/-- The actual image principal short exact sequence has zero native extension class. -/
theorem restricted_extension_class_zero :
    (sequence_shortExact.{0, 0} R Polynomial.X X_leftRegular).extClass.mapExactFunctor restriction =
      0 := by
  rw [Ext.mapExactFunctor_extClass]
  apply extClass_zero_of_retraction
    ((sequence_shortExact.{0, 0} R Polynomial.X X_leftRegular).map_of_exact restriction)
    divXRetraction
  exact restricted_scalar_retraction

/-- Native exact restriction kills the original nonzero coefficient class of one. -/
theorem eOne_restriction_zero : eOne.mapExactFunctor restriction = 0 := by
  rw [eOne_positive]
  change ((sequence_shortExact.{0, 0} R Polynomial.X X_leftRegular).extClass.comp
    (Ext.mk₀ (regularHomFrom R M (1 : k))) (add_zero 1)).mapExactFunctor restriction = 0
  rw [Ext.mapExactFunctor_comp, restricted_extension_class_zero, Ext.zero_comp]

/-- The published class of two is also killed by the same actual exact restriction. -/
theorem eTwo_restriction_zero : eTwo.mapExactFunctor restriction = 0 := by
  rw [← eOne_coefficient, Ext.mapExactFunctor_comp, eOne_restriction_zero, Ext.zero_comp]

/-- The native signed coefficient class retains its negative sign and is killed. -/
theorem eNegative_restriction_zero : eNegative.mapExactFunctor restriction = 0 := by
  rw [eNegative_sign]
  change restriction.mapExtAddHom (quotient.{0, 0} R Polynomial.X) M 1 (-eOne) = 0
  rw [map_neg]
  change -(eOne.mapExactFunctor restriction) = 0
  rw [eOne_restriction_zero, neg_zero]

/-- The intrinsic exact-functor Ext map is not injective, despite ordinary functor faithfulness. -/
theorem exact_restriction_Ext_map_not_injective :
    ¬ Function.Injective (restriction.mapExtAddHom (quotient.{0, 0} R Polynomial.X) M 1) := by
  intro h
  apply eOne_ne_zero
  apply h
  change eOne.mapExactFunctor restriction =
    (0 : Ext (quotient.{0, 0} R Polynomial.X) M 1).mapExactFunctor restriction
  rw [eOne_restriction_zero, Ext.mapExactFunctor_zero]

/-- The actual mapped mixed class has zero native target Ext reader. -/
theorem mappedOne_read :
    ProjectiveResolution.mixedExtClass targetProjective targetInjective 1 mappedOne = 0 := by
  change ProjectiveResolution.mixedExtClass targetProjective targetInjective 1
    (actualComparison.mapClass 1
      (MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedOne nativeI)) = 0
  rw [ExactFunctorMixedComparison.mapClass_ext_read,
    MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedOne_read, eOne_restriction_zero]

theorem mappedTwo_read :
    ProjectiveResolution.mixedExtClass targetProjective targetInjective 1 mappedTwo = 0 := by
  change ProjectiveResolution.mixedExtClass targetProjective targetInjective 1
    (actualComparison.mapClass 1
      (MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedTwo nativeI)) = 0
  rw [ExactFunctorMixedComparison.mapClass_ext_read,
    MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedTwo_read, eTwo_restriction_zero]

theorem mappedNegative_read :
    ProjectiveResolution.mixedExtClass targetProjective targetInjective 1 mappedNegative = 0 := by
  change ProjectiveResolution.mixedExtClass targetProjective targetInjective 1
    (actualComparison.mapClass 1
      (MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedNegative nativeI)) = 0
  rw [ExactFunctorMixedComparison.mapClass_ext_read,
    MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedNegative_read,
    eNegative_restriction_zero]

/-- The image class defined before Ext readout is actually zero. -/
theorem mappedOne_zero : mappedOne = 0 := by
  apply ProjectiveResolution.mixedExtClass_injective targetProjective targetInjective 1
  rw [mappedOne_read, map_zero]

theorem mappedTwo_zero : mappedTwo = 0 := by
  apply ProjectiveResolution.mixedExtClass_injective targetProjective targetInjective 1
  rw [mappedTwo_read, map_zero]

theorem mappedNegative_zero : mappedNegative = 0 := by
  apply ProjectiveResolution.mixedExtClass_injective targetProjective targetInjective 1
  rw [mappedNegative_read, map_zero]

/-- Actual supplied-model mixed transport is not injective for this exact functor. -/
theorem exact_restriction_mixed_map_not_injective :
    ¬ Function.Injective (actualComparison.mapClass 1) := by
  intro h
  apply MathlibExtTest.MixedResolutionNoninvertibleZModFour.mixedOne_ne_zero nativeI
  apply h
  change mappedOne = actualComparison.mapClass 1 0
  rw [mappedOne_zero, map_zero]

/-- The faithful exact restriction retains the nonzero degree-zero identity. -/
theorem restricted_identity_not_zero :
    (Ext.mk₀ (𝟙 M)).mapExactFunctor restriction ≠ 0 := by
  rw [Ext.mapExactFunctor_mk₀, Functor.map_id]
  intro h
  have hi := (Ext.mk₀_eq_zero_iff).1 h
  apply (one_ne_zero : (1 : k) ≠ 0)
  have h₁ := congrArg (fun f : targetCoefficient ⟶ targetCoefficient => f.hom (1 : k)) hi
  simpa using h₁

/-- Every native Yoneda product beginning with this nonzero class is killed by exact restriction. -/
theorem eOne_product_restriction_zero {Z : ModuleCat.{0} Rᵐᵒᵖ} {n p : ℕ}
    (e : Ext M Z n) (h : 1 + n = p) :
    (eOne.comp e h).mapExactFunctor restriction = 0 := by
  rw [Ext.mapExactFunctor_comp, eOne_restriction_zero, Ext.zero_comp]

end MathlibExtTest.ExactRestrictionZModFour
