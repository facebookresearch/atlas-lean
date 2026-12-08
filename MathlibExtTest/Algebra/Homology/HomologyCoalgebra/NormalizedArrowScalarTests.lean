/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowScalarExtension
public import MathlibExt.Algebra.Category.ModuleCat.ArrowScaling
public import MathlibExt.CategoryTheory.Monoidal.NormalizedSkewNaturality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A genuine normalized arrow class under nonflat scalar extension

The finite-arrow coalgebra has a nonzero normalized integral arrow class.
Its double is still nonzero over the integers, while the actual scalar
comparison to `ZMod 2` annihilates that double and retains the generator.
The actual extended arrow-scaling comonoid map annihilates the nonzero
target generator, whereas the earned scalar-extension quotient comparison
is invertible. All target structures and comparisons are constructed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.ComonObj Functor.LaxMonoidal
open scoped TensorProduct ComonObj ModuleCat.ChangeOfRings

namespace ModuleCat.NormalizedArrowScalarTests

open ArrowCoalgebra

/-- The actual integral-to-torsion coefficient homomorphism. -/
def reduction : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
local notation "E" => ModuleCat.extendScalars reduction
local notation "Nℤ" => ArrowCoalgebra.normalized ℤ
local notation "N₂" => ArrowCoalgebra.extendedNormalized reduction

attribute [local instance] ComonObj.instTensorUnit
local instance selectedKernel :
    PreservesLimit (parallelPair (SkewPrimitives.equation (leftPoint ℤ) (rightPoint ℤ)) 0) E :=
  preserves_skewEquation ℤ E
local instance selectedCokernel :
    PreservesColimit (parallelPair (SkewPrimitives.difference (leftPoint ℤ) (rightPoint ℤ)) 0) E :=
  preserves_difference ℤ E

/-- The original normalized integral arrow class. -/
def ξ : Nℤ := arrowClass ℤ (1 : ℤ)

/-- The actual target normalized arrow class. -/
def ζ : N₂ := scalarTargetClass reduction (1 : ZMod 2)

theorem source_class_ne_zero : ξ ≠ 0 := arrowClass_ne_zero ℤ (by norm_num)

theorem source_class_coordinate : normalizedCoordinate ℤ ξ = 1 :=
  congrArg (fun k : 𝟙_ (ModuleCat ℤ) ⟶ 𝟙_ (ModuleCat ℤ) => k (1 : ℤ))
    (arrowClass_coordinate ℤ)

theorem source_double_ne_zero : arrowClass ℤ (2 : ℤ) ≠ 0 :=
  arrowClass_ne_zero ℤ (by norm_num)

theorem source_double : arrowClass ℤ (2 : ℤ) = (2 : ℤ) • ξ := by
  simpa only [ξ, smul_eq_mul, mul_one] using map_smul (arrowClass ℤ) (2 : ℤ) (1 : ℤ)

theorem target_class_ne_zero : ζ ≠ 0 := scalarTargetClass_ne_zero reduction (by norm_num)

theorem target_class_coordinate : (scalarTargetIso reduction).hom ζ = 1 :=
  congrArg (fun k : 𝟙_ (ModuleCat (ZMod 2)) ⟶ 𝟙_ (ModuleCat (ZMod 2)) => k (1 : ZMod 2))
    (scalarTargetClass_coordinate reduction)

theorem scalarMap_generator : scalarMap reduction ξ = ζ := by
  simpa [ξ, ζ, reduction] using scalarMap_arrowClass reduction (1 : ℤ)

theorem scalarMap_double : scalarMap reduction (arrowClass ℤ (2 : ℤ)) = 0 := by
  have h : reduction (2 : ℤ) = 0 := by norm_num [reduction]
  rw [scalarMap_arrowClass, h, map_zero]

/-- The actual source-to-target semilinear comparison is not injective on original classes. -/
theorem scalarMap_not_injective : ¬ Function.Injective (scalarMap reduction) := by
  intro hi
  apply source_double_ne_zero
  exact hi (by simpa only [map_zero] using scalarMap_double)

/-- The actual native scalar functor supports this original comonoid. -/
def supportedArrow : LaxImage.Supported E where
  obj := ArrowCoalgebra.coalgebra ℤ
  property := ⟨inferInstance, inferInstance⟩

/-- The original integral arrow-doubling map in the native supported source category. -/
def supportedScale : supportedArrow ⟶ supportedArrow :=
  ObjectProperty.homMk (Comon.Hom.mk (scaleArrow ℤ (2 : ℤ)))

/-- The actual extended comonoid map induces this native normalized quotient map. -/
def imageScale : N₂ ⟶ N₂ :=
  SkewPrimitives.normalizedMap
    (show 𝟙_ (ModuleCat (ZMod 2)) ⟶ (LaxImage.coalgebra E (carrier ℤ)).X from
      Bimon.LocalImage.skewPoint E (leftPoint ℤ))
    (show 𝟙_ (ModuleCat (ZMod 2)) ⟶ (LaxImage.coalgebra E (carrier ℤ)).X from
      Bimon.LocalImage.skewPoint E (rightPoint ℤ))
    (show 𝟙_ (ModuleCat (ZMod 2)) ⟶ (LaxImage.coalgebra E (carrier ℤ)).X from
      Bimon.LocalImage.skewPoint E (leftPoint ℤ))
    (show 𝟙_ (ModuleCat (ZMod 2)) ⟶ (LaxImage.coalgebra E (carrier ℤ)).X from
      Bimon.LocalImage.skewPoint E (rightPoint ℤ)) (LaxImage.coalgebraMap E supportedScale).hom
    (Bimon.LocalImage.skewPoint_naturality E (leftPoint ℤ) (leftPoint ℤ)
      (scaleArrow ℤ 2) (leftPoint_scaleArrow ℤ 2))
    (Bimon.LocalImage.skewPoint_naturality E (rightPoint ℤ) (rightPoint ℤ)
      (scaleArrow ℤ 2) (rightPoint_scaleArrow ℤ 2))

/-- Actual quotient naturality identifies the extended doubling map on the target generator. -/
theorem imageScale_generator : imageScale ζ = 0 := by
  letI := preserves_difference ℤ E
  have hn := LaxImage.normalizedComparison_naturality E
    (leftPoint ℤ) (rightPoint ℤ) (leftPoint ℤ) (rightPoint ℤ) supportedScale
    (leftPoint_scaleArrow ℤ 2) (rightPoint_scaleArrow ℤ 2)
  have hv := congrArg (fun k : E.obj Nℤ ⟶ N₂ => k ((1 : ZMod 2) ⊗ₜ[ℤ,reduction] ξ)) hn
  change LaxImage.normalizedComparison E (carrier ℤ) (leftPoint ℤ) (rightPoint ℤ)
      (E.map (scaleNormalized ℤ 2) ((1 : ZMod 2) ⊗ₜ[ℤ,reduction] ξ)) =
    imageScale (LaxImage.normalizedComparison E (carrier ℤ) (leftPoint ℤ) (rightPoint ℤ)
      ((1 : ZMod 2) ⊗ₜ[ℤ,reduction] ξ)) at hv
  rw [ModuleCat.ExtendScalars.map_tmul] at hv
  change LaxImage.normalizedComparison E (carrier ℤ) (leftPoint ℤ) (rightPoint ℤ)
      ((1 : ZMod 2) ⊗ₜ[ℤ,reduction] (scaleNormalized ℤ 2 (arrowClass ℤ 1))) = _ at hv
  rw [scaleNormalized_arrowClass, mul_one] at hv
  change scalarMap reduction (arrowClass ℤ 2) = imageScale (scalarMap reduction ξ) at hv
  rw [scalarMap_double, scalarMap_generator] at hv
  exact hv.symm

/-- The actual nonzero target arrow class proves this induced quotient map is not invertible. -/
theorem imageScale_not_isIso : ¬ IsIso imageScale := by
  intro h
  letI := h
  have hi : Function.Injective imageScale := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply target_class_ne_zero
  exact hi (by simpa only [map_zero] using imageScale_generator)

/-- The actual quotient comparison is invertible because the selected source diagrams are earned. -/
theorem actualComparison_isIso :
    IsIso (LaxImage.normalizedComparison E (carrier ℤ) (leftPoint ℤ) (rightPoint ℤ)) := by
  letI := preserves_skewEquation ℤ E
  letI := preserves_difference ℤ E
  rw [← LaxImage.normalizedIso_hom]
  infer_instance

theorem original_arrow_inclusion : skewι ℤ (arrowLift ℤ (1 : ℤ)) = e ℤ 2 := by
  have h := congrArg (fun k : 𝟙_ (ModuleCat ℤ) ⟶ carrier ℤ => k (1 : ℤ)) (arrowLift_ι ℤ)
  simpa only [arrowPoint, LinearMap.toSpanSingleton_apply_one] using h

example : ComonObj.comul (X := carrier ℤ) (e ℤ 2) =
    e ℤ 0 ⊗ₜ[ℤ] e ℤ 2 + e ℤ 2 ⊗ₜ[ℤ] e ℤ 1 := comul_e2 ℤ

example : ξ ≠ 0 ∧ normalizedCoordinate ℤ ξ = 1 :=
  ⟨source_class_ne_zero, source_class_coordinate⟩

example : arrowClass ℤ (2 : ℤ) ≠ 0 ∧ arrowClass ℤ (2 : ℤ) = (2 : ℤ) • ξ :=
  ⟨source_double_ne_zero, source_double⟩

example : skewι ℤ (arrowLift ℤ (1 : ℤ)) = e ℤ 2 := original_arrow_inclusion

example : SkewPrimitives.difference (leftPoint ℤ) (rightPoint ℤ) ≫
    SkewPrimitives.π (leftPoint ℤ) (rightPoint ℤ) = 0 := SkewPrimitives.difference_π _ _

example : ζ ≠ 0 ∧ (scalarTargetIso reduction).hom ζ = 1 :=
  ⟨target_class_ne_zero, target_class_coordinate⟩

example : scalarMap reduction ξ = ζ := scalarMap_generator

example : scalarMap reduction (arrowClass ℤ (2 : ℤ)) = 0 := scalarMap_double

example : ¬ Function.Injective (scalarMap reduction) := scalarMap_not_injective

example : scaleNormalized ℤ (2 : ℤ) ξ = arrowClass ℤ (2 : ℤ) := by
  simpa only [ξ, mul_one] using scaleNormalized_arrowClass ℤ (2 : ℤ) (1 : ℤ)

example : imageScale ζ = 0 ∧ ¬ IsIso imageScale := ⟨imageScale_generator, imageScale_not_isIso⟩

example : IsIso (LaxImage.normalizedComparison E (carrier ℤ) (leftPoint ℤ) (rightPoint ℤ)) :=
  actualComparison_isIso

end ModuleCat.NormalizedArrowScalarTests
