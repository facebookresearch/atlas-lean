/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowNormalizedSkew

/-!
# Scaling the actual skew arrow

Scaling the original arrow coordinate while fixing both vertices is an
actual comonoid endomorphism. Native point-preserving quotient descent
induces its normalized map. The original coordinate is multiplied by
the chosen scalar; this is proved on the actual quotient projection.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.ComonObj
open scoped TensorProduct ComonObj

universe u

namespace ModuleCat.ArrowCoalgebra

variable (R : Type u) [CommRing R]

/-- The original finite-coordinate linear arrow scaling. -/
def scaleArrowLinear (c : R) : carrier R →ₗ[R] carrier R :=
  (LinearMap.toSpanSingleton R _ (e R 0)).comp (LinearMap.proj 0) +
  (LinearMap.toSpanSingleton R _ (e R 1)).comp (LinearMap.proj 1) +
  (LinearMap.toSpanSingleton R _ (c • e R 2)).comp (LinearMap.proj 2)

/-- The actual source-carrier endomorphism. -/
def scaleArrow (c : R) : carrier R ⟶ carrier R := ModuleCat.ofHom (scaleArrowLinear R c)

/-- Native counit and coproduct calculations prove actual comonoid preservation. -/
instance scaleArrow_isComonHom (c : R) : IsComonHom (scaleArrow R c) where
  hom_counit := by ext x; simp [scaleArrow, scaleArrowLinear, comonObj, counitLinear, e]
  hom_comul := by
    apply ModuleCat.hom_ext
    apply (Pi.basisFun R (Fin 3)).ext
    intro i
    simp only [Pi.basisFun_apply]
    change comulLinear R (scaleArrowLinear R c (e R i)) =
      TensorProduct.map (scaleArrowLinear R c) (scaleArrowLinear R c) (comulLinear R (e R i))
    fin_cases i <;> simp [scaleArrowLinear, e, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

theorem leftPoint_scaleArrow (c : R) : leftPoint R ≫ scaleArrow R c = leftPoint R := by
  ext r
  simp [leftPoint, scaleArrow, scaleArrowLinear, e]

theorem rightPoint_scaleArrow (c : R) : rightPoint R ≫ scaleArrow R c = rightPoint R := by
  ext r
  simp [rightPoint, scaleArrow, scaleArrowLinear, e]

/-- The actual point-preserving comonoid map descends by native normalized quotient maps. -/
def scaleNormalized (c : R) : normalized R ⟶ normalized R :=
  SkewPrimitives.normalizedMap (leftPoint R) (rightPoint R) (leftPoint R) (rightPoint R)
    (scaleArrow R c) (leftPoint_scaleArrow R c) (rightPoint_scaleArrow R c)

/-- The original scalar endomorphism on the tensor unit. -/
def coefficientEnd (c : R) : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R R c)

/-- The actual quotient projection proves coordinate naturality of arrow scaling. -/
@[reassoc]
theorem scaleNormalized_coordinate (c : R) :
    scaleNormalized R c ≫ normalizedCoordinate R = normalizedCoordinate R ≫ coefficientEnd R c := by
  apply SkewPrimitives.normalized_hom_ext (leftPoint R) (rightPoint R)
  rw [← Category.assoc, scaleNormalized, SkewPrimitives.π_normalizedMap,
    Category.assoc, π_normalizedCoordinate, ← Category.assoc, π_normalizedCoordinate]
  rw [arrowCoordinate, ← Category.assoc, SkewPrimitives.map_ι]
  ext x
  simp [scaleArrow, scaleArrowLinear, coefficientEnd, e, mul_comm]

/-- Actual normalized arrow values are multiplied by the actual original scalar. -/
theorem scaleNormalized_arrowClass (c r : R) :
    scaleNormalized R c (arrowClass R r) = arrowClass R (c * r) := by
  have hi : Function.Injective (normalizedCoordinate R) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  have hc := congrArg (fun k : normalized R ⟶ 𝟙_ (ModuleCat.{u} R) => k (arrowClass R r))
    (scaleNormalized_coordinate R c)
  have hr := congrArg (fun k : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R) => k r)
    (arrowClass_coordinate R)
  have hcr := congrArg (fun k : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R) => k (c * r))
    (arrowClass_coordinate R)
  simpa only [hr, coefficientEnd, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, hcr] using hc

end ModuleCat.ArrowCoalgebra
