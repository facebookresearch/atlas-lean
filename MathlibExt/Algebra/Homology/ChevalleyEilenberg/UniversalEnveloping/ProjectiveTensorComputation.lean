/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveRightTensor
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveVariance
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.DerivedAlong

/-!
# Projective CE tensor computations in a common module universe

Lift the genuine projective enveloping resolution to the common ring,
Lie and coefficient carrier universe. Balanced tensor cancellation removes
the carrier lift and the regular enveloping factor, with the original
signed right-coefficient differential. The resulting native homology
comparison computes balanced Tor for projective Lie modules and arbitrary
right coefficients, without a coefficient flatness condition.
-/

@[expose] public section
noncomputable section

universe u v v' w

open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

variable (N : ModuleCat.{max u v v' w} Uᵐᵒᵖ)

/-- The exact CE resolution after common-universe lift and application of the fixed-right tensor
functor. -/
def projectiveRightTensorEnvelopingComplexAt : ChainComplex (ModuleCat.{max u v v' w} R) ℕ := by
  letI :
    (ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
    ModuleCat.{max u v v' w} R).Additive :=
    ModuleCat.BalancedTensor.additive.{u, max u v, max u v v' w, max u v v' w} R U N
  exact
    ((ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
      ModuleCat.{max u v v' w} R).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex

/-- Up/down coordinates in the exact canonical ground scalar structure. -/
def projectiveLiftedEnvelopingGroundEquiv (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap R U)).obj
      ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X n) ≃ₗ[R]
      envelopingGroundObject R L n := by
  letI : Module R ((envelopingComplex R L).X n) :=
    Module.compHom ((envelopingComplex R L).X n) (algebraMap R U)
  letI : IsScalarTower R U ((envelopingComplex R L).X n) :=
    IsScalarTower.of_compHom R U ((envelopingComplex R L).X n)
  exact (ULift.moduleEquiv : ULift.{max u v v' w} ((envelopingComplex R L).X n) ≃ₗ[U]
    (envelopingComplex R L).X n).restrictScalars R

/-- The tensor cancellation coordinates after lift. -/
def projectiveRightTensorCoordinatesAt (n : ℕ) :
    (projectiveRightTensorEnvelopingComplexAt.{u, v, v', w} R L N).X n ≃ₗ[R] (rightEnvelopingCoefficientComplex R L N).X n :=
  (TensorProduct.Balanced.congr (LinearEquiv.refl R N) (projectiveLiftedEnvelopingGroundEquiv.{u, v, v', w} R L n)
    (fun _ _ => rfl) (fun u z =>
      (ULift.moduleEquiv : ULift.{max u v v' w} ((envelopingComplex R L).X n) ≃ₗ[U]
        (envelopingComplex R L).X n).map_smul u z)).trans (rightTensorCoordinates R L N n)

theorem projectiveRightTensorCoordinatesAt_mk_up (n : ℕ) (m : N) (z : (envelopingComplex R L).X n) :
    projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N n
      (TensorProduct.Balanced.mk R U N
        ((ModuleCat.restrictScalars (algebraMap R U)).obj
          ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X n)) m (ULift.up z)) =
      rightTensorCoordinates R L N n
        (TensorProduct.Balanced.mk R U N (envelopingGroundObject R L n) m z) := by
  simp only [projectiveRightTensorCoordinatesAt, LinearEquiv.trans_apply, TensorProduct.Balanced.congr_mk,
    LinearEquiv.refl_apply]
  rfl

theorem projectiveRightTensorCoordinatesAt_mk_tmul (n : ℕ) (m : N) (x : ⋀[R]^n L)
    (u : regularCoefficients R L) :
    projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N n
      (TensorProduct.Balanced.mk R U N
        ((ModuleCat.restrictScalars (algebraMap R U)).obj
          ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X n)) m
          (ULift.up (x ⊗ₜ[R] u))) = x ⊗ₜ[R] (op u • m) := by
  rw [projectiveRightTensorCoordinatesAt_mk_up, rightTensorCoordinates_mk_tmul]

theorem projectiveRightTensorCoordinatesAt_d (n : ℕ) :
    (projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N n).toLinearMap.comp
      ((projectiveRightTensorEnvelopingComplexAt.{u, v, v', w} R L N).d (n + 1) n).hom =
      (coefficientDifferential R L (rightCoefficients R L N) n).comp
        (projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N (n + 1)).toLinearMap := by
  apply TensorProduct.Balanced.hom_ext
  intro m z
  cases z with
  | up z =>
      change projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N n
        (TensorProduct.Balanced.mk R U N
          ((ModuleCat.restrictScalars (algebraMap R U)).obj
            ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X n)) m
            (ULift.up (((envelopingComplex R L).d (n + 1) n).hom z))) =
        coefficientDifferential R L (rightCoefficients R L N) n
          (projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N (n + 1)
            (TensorProduct.Balanced.mk R U N
              ((ModuleCat.restrictScalars (algebraMap R U)).obj
                ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X (n + 1))) m
                (ULift.up z)))
      let z₀ : (envelopingComplex R L).X (n + 1) := z
      have hLeft := projectiveRightTensorCoordinatesAt_mk_up.{u, v, v', w} R L N n m
        (((envelopingComplex R L).d (n + 1) n).hom z₀)
      have hRight := projectiveRightTensorCoordinatesAt_mk_up.{u, v, v', w} R L N (n + 1) m z₀
      have hCore := LinearMap.congr_fun (rightTensorCoordinates_d R L N n)
        (TensorProduct.Balanced.mk R U N (envelopingGroundObject R L (n + 1)) m z₀)
      have hD := rightTensorEnvelopingComplex_d_mk R L N n m z₀
      have hValue := (congrArg (rightTensorCoordinates R L N n) hD).symm.trans hCore
      have hGround := envelopingGroundDifferential_apply R L n z₀
      exact hLeft.trans
        (((congrArg (fun z : envelopingGroundObject R L n =>
          rightTensorCoordinates R L N n (TensorProduct.Balanced.mk R U N
            (envelopingGroundObject R L n) m z)) hGround).symm.trans hValue).trans
          (congrArg (coefficientDifferential R L (rightCoefficients R L N) n) hRight.symm))


/-- The exact CE coefficient complex is the lifted resolution tensor, through the cancellation
coordinates. -/
def projectiveRightTensorCoefficientIsoAt :
    projectiveRightTensorEnvelopingComplexAt.{u, v, v', w} R L N ≅ rightEnvelopingCoefficientComplex R L N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N n).toModuleIso) (by
      intro i j hij
      change j + 1 = i at hij
      subst i
      apply ModuleCat.hom_ext
      rw [coefficientComplex_d_succ]
      exact (projectiveRightTensorCoordinatesAt_d.{u, v, v', w} R L N j).symm)

/-- The coefficient CE homology computes Tor in the common module-category universe. -/
def projectiveRightCoefficientHomologyIsoTorAt (n : ℕ) :
    (rightEnvelopingCoefficientComplex R L N).homology n ≅
      ((ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
        ModuleCat.{max u v v' w} R).leftDerived n).obj (liftedEnvelopingTrivial.{u, v, max u v v' w} R L) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{max u v v' w} R) (ComplexShape.down ℕ) n).mapIso
    (projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N).symm ≪≫
      ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).isoLeftDerivedObj
      (ModuleCat.BalancedTensor.functor R U N : (ModuleCat.{max u v v' w} (UniversalEnvelopingAlgebra R L)) ⥤
      ModuleCat.{max u v v' w} R) n).symm


end ChevalleyEilenberg
