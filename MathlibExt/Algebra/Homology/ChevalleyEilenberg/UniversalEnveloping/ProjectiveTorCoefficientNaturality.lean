/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveTensorComputation

/-!
# Coefficient naturality of the projective balanced Tor computation

For a projective underlying Lie module, arbitrary right enveloping maps
act on the actual CE coefficient complex and on the fixed-coefficient
balanced tensor functor. The cancellation coordinates commute with these
maps. Native derivation of the ground-linear coefficient transformation
therefore commutes with the projective CE/Tor comparison.

The derived coefficient map is built by the native left-derived functor
before invoking the CE comparison. No coefficient flatness, coefficient
projectivity or desired comparison is assumed.
-/

@[expose] public section
noncomputable section

universe u v v' w

open CategoryTheory MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

variable {N N' : ModuleCat.{max u v v' w} Uᵐᵒᵖ} (g : N ⟶ N')

local instance tensorCoefficient_additive (Q : ModuleCat.{max u v v' w} Uᵐᵒᵖ) :
    (ModuleCat.BalancedTensor.functor R U Q : ModuleCat.{max u v v' w} U ⥤
      ModuleCat.{max u v v' w} R).Additive := ModuleCat.BalancedTensor.additive R U Q

/-- The actual right coefficient map on the projective resolution after
application of balanced tensor. -/
def projectiveRightTensorCoefficientResolutionMapAt :
    projectiveRightTensorEnvelopingComplexAt.{u, v, v', w} R L N ⟶
      projectiveRightTensorEnvelopingComplexAt.{u, v, v', w} R L N' :=
  (NatTrans.mapHomologicalComplex
    (ModuleCat.BalancedTensor.groundCoefficientTransformation R U g)
    (ComplexShape.down ℕ)).app
      (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex

/-- Tensor cancellation is natural under every actual right coefficient
morphism, including its full enveloping action. -/
theorem projectiveRightTensorCoefficientIsoAt_coefficient_naturality :
    projectiveRightTensorCoefficientResolutionMapAt R L g ≫
        (projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N').hom =
      (projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N).hom ≫
        coefficientComplexMap R L (rightCoefficients R L N) (rightCoefficientsMap R L g) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m z
  let X := (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L).complex.X n
  letI : Module R X := Module.compHom X (algebraMap R U)
  let A := ((projectiveRightTensorCoefficientResolutionMapAt R L g ≫
    (projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N').hom).f n).hom.comp
      (TensorProduct.Balanced.mk R U N X m)
  let B := (((projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N).hom ≫
    coefficientComplexMap R L (rightCoefficients R L N) (rightCoefficientsMap R L g)).f n).hom.comp
      (TensorProduct.Balanced.mk R U N X m)
  change A z = B z
  cases z with
  | up z =>
      induction z using TensorProduct.induction_on with
      | zero =>
          change A 0 = B 0
          exact A.map_zero.trans B.map_zero.symm
      | add z z' hz hz' =>
          change A (ULift.up z + ULift.up z') = B (ULift.up z + ULift.up z')
          exact (A.map_add _ _).trans ((congrArg₂ (fun x y => x + y) hz hz').trans
            (B.map_add _ _).symm)
      | tmul x a =>
          change projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N' n
              ((ModuleCat.BalancedTensor.groundCoefficientComponent R U g X).hom
                (TensorProduct.Balanced.mk R U N X m (ULift.up (x ⊗ₜ[R] a)))) =
            ((coefficientComplexMap R L (rightCoefficients R L N)
              (rightCoefficientsMap R L g)).f n).hom
                (projectiveRightTensorCoordinatesAt.{u, v, v', w} R L N n
                  (TensorProduct.Balanced.mk R U N X m (ULift.up (x ⊗ₜ[R] a))))
          rw [ModuleCat.BalancedTensor.groundCoefficientComponent_mk,
            projectiveRightTensorCoordinatesAt_mk_tmul,
            projectiveRightTensorCoordinatesAt_mk_tmul, coefficientComplexMap_f]
          change x ⊗ₜ[R] (op a • g.hom m) =
            TensorProduct.map LinearMap.id (rightCoefficientsMap R L g).toLinearMap
              (x ⊗ₜ[R] (op a • m))
          rw [TensorProduct.map_tmul]
          change x ⊗ₜ[R] (op a • g.hom m) = x ⊗ₜ[R] g.hom (op a • m)
          rw [g.hom.map_smul]

/-- The projective CE/Tor isomorphism is natural under the independently
derived ground-linear right coefficient transformation. -/
theorem projectiveRightCoefficientHomologyIsoTorAt_coefficient_naturality (n : ℕ) :
    HomologicalComplex.homologyMap
        (coefficientComplexMap R L (rightCoefficients R L N) (rightCoefficientsMap R L g)) n ≫
      (projectiveRightCoefficientHomologyIsoTorAt.{u, v, v', w} R L N' n).hom =
    (projectiveRightCoefficientHomologyIsoTorAt.{u, v, v', w} R L N n).hom ≫
      (ModuleCat.BalancedTensor.groundCoefficientDerivedMap R g n).app
        (liftedEnvelopingTrivial.{u, v, max u v v' w} R L) := by
  let P := liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v v' w} R L
  let e := projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N
  let e' := projectiveRightTensorCoefficientIsoAt.{u, v, v', w} R L N'
  let a := projectiveRightTensorCoefficientResolutionMapAt R L g
  let b := coefficientComplexMap R L (rightCoefficients R L N) (rightCoefficientsMap R L g)
  have h : b ≫ e'.inv = e.inv ≫ a := by
    apply (cancel_epi e.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc,
      ← projectiveRightTensorCoefficientIsoAt_coefficient_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hH : HomologicalComplex.homologyMap b n ≫ HomologicalComplex.homologyMap e'.inv n =
      HomologicalComplex.homologyMap e.inv n ≫ HomologicalComplex.homologyMap a n := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f => HomologicalComplex.homologyMap f n) h
  unfold ModuleCat.BalancedTensor.groundCoefficientDerivedMap
  rw [P.leftDerived_app_eq]
  change HomologicalComplex.homologyMap b n ≫
      (HomologicalComplex.homologyMap e'.inv n ≫
        (P.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U N') n).inv) =
    (HomologicalComplex.homologyMap e.inv n ≫
      (P.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U N) n).inv) ≫
      ((P.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U N) n).hom ≫
        HomologicalComplex.homologyMap a n ≫
          (P.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U N') n).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using congrArg
    (fun t => t ≫ (P.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U N') n).inv) hH

end ChevalleyEilenberg
