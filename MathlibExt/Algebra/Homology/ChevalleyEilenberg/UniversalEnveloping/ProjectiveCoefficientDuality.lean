/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.LinearDualComplex
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveCoefficientNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveTorCoefficientNaturality

/-!
# Ground-linear duality of projective CE coefficient complexes

For a projective Lie module, right enveloping coefficients `N` and a
ground target `I`, left enveloping coefficients `Hom_R(N,I)` have the
native precomposition action. The actual lifted CE Hom complex and the
balanced tensor–Hom adjunction identify its exterior cochains with the
ground-linear dual of the original right-coefficient CE chains.

All signed differentials are inherited from the published CE coordinates;
the Hom differential is positive precomposition. The comparison evaluates
`f(x)(n)` on the original exterior-first tensor `x ⊗ n`, and is natural
under every right coefficient map. No flatness of `N`, injectivity of `I`
or enveloping action on `I` is required at the cochain level.
-/

@[expose] public section
noncomputable section

universe u v w z

open CategoryTheory MulOpposite Opposite
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

variable (N : ModuleCat.{max u v w z} Uᵐᵒᵖ) (I : ModuleCat.{max u v w z} R)

local notation "M" => ModuleCat.BalancedTensor.rightCoefficientHom R U N I
local notation "P" => liftedEnvelopingProjectiveResolutionOfProjective.{u, v, max u v w z} R L

/-- The coefficient lift is removed by the original native module
isomorphism in the same common carrier universe. -/
def projectiveDualCoefficientUnliftIso : liftedLeftCoefficient R L M ≅ M :=
  (ULift.moduleEquiv : ULift.{max u v} M ≃ₗ[U] M).toModuleIso

private def liftedCoefficientNativeDualIso :
    liftedEnvelopingHomComplexOfProjective R L M ≅
      HomologicalComplex.linearDualComplex R (ModuleCat.{max u v w z} U)
        (liftedLeftCoefficient R L M) (ComplexShape.down ℕ) P.complex :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by intro _ _ _; rfl)

/-- The signed native exterior cochain complex with the actual Hom
coefficient module is the ground-linear dual of the original right CE
chain complex. This uses the genuine projective resolution and both
published cancellation-coordinate isomorphisms. -/
def projectiveCoefficientDualCochainIso :
    leftCoefficientCochainComplex R L M ≅
      HomologicalComplex.linearDualComplex R (ModuleCat.{max u v w z} R) I
        (ComplexShape.down ℕ) (rightEnvelopingCoefficientComplex R L N) :=
  (projectiveEnvelopingCochainIso R L M).symm ≪≫
    liftedCoefficientNativeDualIso R L N I ≪≫
    HomologicalComplex.linearDualTargetIso R (ModuleCat.{max u v w z} U)
      (liftedLeftCoefficient R L M) (ComplexShape.down ℕ)
      (projectiveDualCoefficientUnliftIso R L N I) P.complex ≪≫
    ModuleCat.BalancedTensor.groundBalancedDualComplexIso.{u, max u v, max w z} R U N I P.complex ≪≫
    (HomologicalComplex.linearDualIso R (ModuleCat.{max u v w z} R) I (ComplexShape.down ℕ)
      (projectiveRightTensorCoefficientIsoAt.{u, v, z, w} R L N)).symm

/-- Inverse tensor coordinates recover a pure exterior tensor by the
regular enveloping unit and the original coefficient representative. -/
theorem projectiveRightTensorCoefficientIsoAt_inv_tmul (n : ℕ) (x : ⋀[R]^n L) (m : N) :
    ((projectiveRightTensorCoefficientIsoAt.{u, v, z, w} R L N).inv.f n).hom (x ⊗ₜ[R] m) =
      TensorProduct.Balanced.mk R U N
        ((ModuleCat.restrictScalars (algebraMap R U)).obj (P.complex.X n)) m
          (ULift.up (x ⊗ₜ[R] (1 : regularCoefficients R L))) := by
  change (projectiveRightTensorCoordinatesAt.{u, v, z, w} R L N n).symm (x ⊗ₜ[R] m) = _
  apply (projectiveRightTensorCoordinatesAt.{u, v, z, w} R L N n).injective
  rw [LinearEquiv.apply_symm_apply, projectiveRightTensorCoordinatesAt_mk_tmul]
  simp only [MulOpposite.op_one, one_smul]

/-- Cochain duality evaluates the original cochain on the original
exterior-first tensor, including the actual coefficient Hom value. -/
@[simp]
theorem projectiveCoefficientDualCochainIso_hom_f_apply (n : ℕ)
    (f : (leftCoefficientCochainComplex R L M).X n) (x : ⋀[R]^n L) (m : N) :
    (((projectiveCoefficientDualCochainIso R L N I).hom.f n).hom f).hom (x ⊗ₜ[R] m) = f x m := by
  change (((ModuleCat.BalancedTensor.groundBalancedDualEquiv.{u, max u v, max w z} R U N I
      (P.complex.X n))
      (((projectiveEnvelopingCochainIso R L M).inv.f n).hom f ≫
        (projectiveDualCoefficientUnliftIso R L N I).hom)).hom)
    (((projectiveRightTensorCoefficientIsoAt.{u, v, z, w} R L N).inv.f n).hom (x ⊗ₜ[R] m)) = _
  rw [projectiveRightTensorCoefficientIsoAt_inv_tmul,
    ModuleCat.BalancedTensor.groundBalancedDualEquiv_mk]
  change ((envelopingHomCoordinates R L M n).symm f
    (x ⊗ₜ[R] (1 : regularCoefficients R L))) m = f x m
  rw [envelopingHomCoordinates_symm_tmul, one_smul]

/-- The original right coefficient complex map, with its native negative
Lie action and full signed chain differential. -/
abbrev projectiveRightDualityCoefficientMap
    {N' : ModuleCat.{max u v w z} Uᵐᵒᵖ} (g : N ⟶ N') :
    rightEnvelopingCoefficientComplex R L N ⟶ rightEnvelopingCoefficientComplex R L N' :=
  coefficientComplexMap R L (rightCoefficients R L N) (rightCoefficientsMap R L g)

/-- Covariance of right coefficient chains corresponds to actual
contravariance of their ground-linear Hom coefficients. -/
@[reassoc]
theorem projectiveCoefficientDualCochainIso_naturality_coefficient
    {N' : ModuleCat.{max u v w z} Uᵐᵒᵖ} (g : N ⟶ N') :
    projectiveCoefficientCochainMap R L (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I) ≫
        (projectiveCoefficientDualCochainIso R L N I).hom =
      (projectiveCoefficientDualCochainIso R L N' I).hom ≫
        HomologicalComplex.linearDualMap R (ModuleCat.{max u v w z} R) I (ComplexShape.down ℕ)
          (projectiveRightDualityCoefficientMap R L N g) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext f
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x m
  change (((projectiveCoefficientDualCochainIso R L N I).hom.f n).hom
      (((projectiveCoefficientCochainMap R L
        (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U g I)).f n).hom f)).hom
      (x ⊗ₜ[R] m) =
    (((projectiveCoefficientDualCochainIso R L N' I).hom.f n).hom f).hom
      (((projectiveRightDualityCoefficientMap R L N g).f n).hom (x ⊗ₜ[R] m))
  rw [projectiveCoefficientDualCochainIso_hom_f_apply,
    projectiveCoefficientCochainMap_f_apply_value,
    ModuleCat.BalancedTensor.rightCoefficientHomPrecomp_apply,
    coefficientComplexMap_f_tmul, projectiveCoefficientDualCochainIso_hom_f_apply]
  rfl

/-- The Hom coefficient action is zero on Lie generators whenever the
original right coefficient action is zero. The ground target remains
arbitrary and has no supplied enveloping action. -/
theorem projectiveDualCoefficient_generator_zero
    (hN : ∀ (x : L) (m : N), op (UniversalEnvelopingAlgebra.ι R x) • m = 0)
    (x : L) (f : M) : UniversalEnvelopingAlgebra.ι R x • f = 0 := by
  apply LinearMap.ext
  intro m
  rw [ModuleCat.BalancedTensor.rightCoefficientHom_smul_apply, hN, f.map_zero]
  rfl

/-- Ground target morphisms act by the original coefficient
postcomposition on cochains and by postcomposition on their dual values. -/
@[reassoc]
theorem projectiveCoefficientDualCochainIso_naturality_target
    {I' : ModuleCat.{max u v w z} R} (h : I ⟶ I') :
    projectiveCoefficientCochainMap R L
        (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h) ≫
      (projectiveCoefficientDualCochainIso R L N I').hom =
    (projectiveCoefficientDualCochainIso R L N I).hom ≫
      HomologicalComplex.linearDualTargetMap R (ModuleCat.{max u v w z} R) I
        (ComplexShape.down ℕ) h (rightEnvelopingCoefficientComplex R L N) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext f
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x m
  change (((projectiveCoefficientDualCochainIso R L N I').hom.f n).hom
      (((projectiveCoefficientCochainMap R L
        (ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U N h)).f n).hom f)).hom
      (x ⊗ₜ[R] m) =
    h.hom ((((projectiveCoefficientDualCochainIso R L N I).hom.f n).hom f).hom (x ⊗ₜ[R] m))
  rw [projectiveCoefficientDualCochainIso_hom_f_apply,
    projectiveCoefficientCochainMap_f_apply_value,
    ModuleCat.BalancedTensor.rightCoefficientHomPostcomp_apply,
    projectiveCoefficientDualCochainIso_hom_f_apply]

end ChevalleyEilenberg
