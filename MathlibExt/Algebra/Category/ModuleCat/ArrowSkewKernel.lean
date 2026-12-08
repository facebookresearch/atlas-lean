/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowCoalgebra
public import MathlibExt.CategoryTheory.Monoidal.ComonAugmentationKernel
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Coordinates of the finite-arrow skew kernel

The actual skew equation factors through the vertex-coordinate sum and a
split tensor-coordinate inclusion. Its kernel consists of the vertex
difference and the arrow. Native kernel descent supplies the retraction,
and explicit finite coordinates prove that it splits the original inclusion.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.ComonObj
open scoped TensorProduct ComonObj

universe u

namespace ModuleCat.ArrowCoalgebra

variable (R : Type u) [CommRing R]

/-- The original pair of actual group-like points determines this native skew kernel. -/
abbrev skewKernel : ModuleCat.{u} R := SkewPrimitives.object (leftPoint R) (rightPoint R)

/-- Its native inclusion into the original finite-arrow coalgebra. -/
def skewι : skewKernel R ⟶ carrier R := SkewPrimitives.ι (leftPoint R) (rightPoint R)

/-- The tensor-coordinate inclusion occurring in the original skew equation. -/
def tensorVertex : 𝟙_ (ModuleCat.{u} R) ⟶ carrier R ⊗ carrier R :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (-(e R 0 ⊗ₜ[R] e R 1)))

/-- The negative vertex-pair coordinate detects the actual tensor inclusion. -/
def tensorDetector : carrier R ⊗ carrier R ⟶ 𝟙_ (ModuleCat.{u} R) :=
  ModuleCat.ofHom (-(TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 1)))

/-- Tensor-coordinate detection supplies an actual split monomorphism. -/
def tensorVertexSplitMono : SplitMono (tensorVertex R) where
  retraction := tensorDetector R
  id := by
    ext r
    simp [tensorVertex, tensorDetector, TensorProduct.map_tmul, e]

private theorem rightInsertion_apply (x : carrier R) :
    SkewPrimitives.rightInsertion (rightPoint R) x = x ⊗ₜ[R] e R 1 := by
  change TensorProduct.map LinearMap.id (LinearMap.toSpanSingleton R _ (e R 1))
    ((TensorProduct.rid R (carrier R)).symm x) = _
  simp [TensorProduct.rid_symm_apply]

private theorem leftInsertion_apply (x : carrier R) :
    SkewPrimitives.leftInsertion (leftPoint R) x = e R 0 ⊗ₜ[R] x := by
  change TensorProduct.map (LinearMap.toSpanSingleton R _ (e R 0)) LinearMap.id
    ((TensorProduct.lid R (carrier R)).symm x) = _
  simp [TensorProduct.lid_symm_apply]

/-- The actual skew equation is the vertex sum followed by the split tensor coordinate. -/
theorem equation_factor :
    SkewPrimitives.equation (leftPoint R) (rightPoint R) =
      ModuleCat.ofHom (counitLinear R) ≫ tensorVertex R := by
  apply ModuleCat.hom_ext
  apply (Pi.basisFun R (Fin 3)).ext
  intro i
  simp only [Pi.basisFun_apply]
  change comulLinear R (e R i) -
      (SkewPrimitives.rightInsertion (rightPoint R) (e R i) +
        SkewPrimitives.leftInsertion (leftPoint R) (e R i)) =
    counitLinear R (e R i) • (-(e R 0 ⊗ₜ[R] e R 1))
  rw [rightInsertion_apply, leftInsertion_apply]
  fin_cases i <;> simp only [comul_e0, comul_e1, comul_e2,
    counit_e0, counit_e1, counit_e2, one_smul, zero_smul] <;> abel

/-- The native skew inclusion has zero vertex-coordinate sum. -/
theorem skewι_counit : skewι R ≫ ModuleCat.ofHom (counitLinear R) = 0 :=
  SkewPrimitives.counit_eq_zero (leftPoint R) (rightPoint R)
    (by simpa using IsComonHom.hom_counit (leftPoint R))
    (by simpa using IsComonHom.hom_counit (rightPoint R))
    (skewι R) (kernel.condition (SkewPrimitives.equation (leftPoint R) (rightPoint R)))

/-- Actual skew-kernel elements have the vertex-difference and arrow coordinates. -/
theorem skew_coordinates (x : skewKernel R) :
    skewι R x = (skewι R x) 0 • (e R 0 - e R 1) + (skewι R x) 2 • e R 2 := by
  have hs := congrArg (fun f : skewKernel R ⟶ 𝟙_ (ModuleCat.{u} R) => f x) (skewι_counit R)
  change (skewι R x) 0 + (skewι R x) 1 = 0 at hs
  have h1 : (skewι R x) 1 = -(skewι R x) 0 := by
    calc
      _ = ((skewι R x) 0 + (skewι R x) 1) - (skewι R x) 0 := by abel
      _ = -(skewι R x) 0 := by rw [hs]; simp
  ext i
  fin_cases i <;> simp [e, h1]

/-- The actual projection onto the vertex-difference and arrow coordinates. -/
def retractionLinear : carrier R →ₗ[R] carrier R :=
  (LinearMap.toSpanSingleton R _ (e R 0 - e R 1)).comp (LinearMap.proj 0) +
    (LinearMap.toSpanSingleton R _ (e R 2)).comp (LinearMap.proj 2)

theorem retractionLinear_apply (x : carrier R) :
    retractionLinear R x = x 0 • (e R 0 - e R 1) + x 2 • e R 2 := rfl

/-- Native kernel descent of the actual finite-coordinate projection. -/
def skewRetraction : carrier R ⟶ skewKernel R :=
  kernel.lift _ (ModuleCat.ofHom (retractionLinear R)) (by
    have hz : ModuleCat.ofHom (retractionLinear R) ≫ ModuleCat.ofHom (counitLinear R) = 0 := by
      ext x
      simp [retractionLinear, counitLinear, e]
    rw [equation_factor, ← Category.assoc, hz, zero_comp])

/-- The descended retraction retains the original finite-coordinate projection. -/
@[reassoc (attr := simp)]
theorem skewRetraction_ι : skewRetraction R ≫ skewι R = ModuleCat.ofHom (retractionLinear R) :=
  kernel.lift_ι _ _ _

/-- This retraction actually splits the original skew-kernel inclusion. -/
@[simp]
theorem skewι_retraction : skewι R ≫ skewRetraction R = 𝟙 (skewKernel R) := by
  apply SkewPrimitives.hom_ext (leftPoint R) (rightPoint R)
  rw [Category.assoc, skewRetraction_ι, Category.id_comp]
  ext x
  exact (skew_coordinates R x).symm

end ModuleCat.ArrowCoalgebra
