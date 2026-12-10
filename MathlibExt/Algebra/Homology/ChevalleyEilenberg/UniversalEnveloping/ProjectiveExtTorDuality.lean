/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveCoefficientDuality

/-!
# Ground-injective Ext–Tor duality for projective Lie modules

Let the underlying ground Lie module be projective, `N` an arbitrary
right enveloping module and `I` an injective ground module. The actual
native projective CE resolution computes Ext with left coefficients
`Hom_R(N,I)` and balanced Tor with right coefficients `N`. The signed
cochain comparison and exact ground-linear Hom identify
`Ext_U^n(R,Hom_R(N,I))` with `Hom_R(Tor_n^U(N,R),I)`.

The only injectivity input is on the ground target. No enveloping action
on that target and no coefficient flatness or projectivity are required.
The Ext and Tor objects are the existing native derived functors; the
comparison is constructed from the actual CE maps, not supplied as data.
-/

@[expose] public section
noncomputable section

universe u v w z

open CategoryTheory Opposite MulOpposite
open scoped ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

variable (N : ModuleCat.{max u v w z} Uᵐᵒᵖ)
  (I : ModuleCat.{max u v w z} R) [Injective I]

local notation "M" => ModuleCat.BalancedTensor.rightCoefficientHom R U N I

local instance tensorExtDual_additive (Q : ModuleCat.{max u v w z} Uᵐᵒᵖ) :
    (ModuleCat.BalancedTensor.functor R U Q : ModuleCat.{max u v w z} U ⥤
      ModuleCat.{max u v w z} R).Additive := ModuleCat.BalancedTensor.additive R U Q

/-- The existing canonical balanced Tor object at the lifted trivial
left enveloping module in the common module universe. -/
abbrev projectiveDualityTor (n : ℕ) : ModuleCat.{max u v w z} R :=
  ((ModuleCat.BalancedTensor.functor R U N : ModuleCat.{max u v w z} U ⥤
    ModuleCat.{max u v w z} R).leftDerived n).obj
      (liftedEnvelopingTrivial.{u, v, max u v w z} R L)

/-- Signed native exterior cohomology with actual Hom coefficients is
represented ground-linear Hom from the original right coefficient homology. -/
def projectiveCoefficientDualCohomologyIso (n : ℕ) :
    (leftCoefficientCochainComplex R L M).homology n ≅
      ModuleCat.of R ((rightEnvelopingCoefficientComplex R L N).homology n ⟶ I) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{max u v w z} R)
    (ComplexShape.up ℕ) n).mapIso (projectiveCoefficientDualCochainIso R L N I) ≪≫
    HomologicalComplex.linearDualHomologyIso R (ModuleCat.{max u v w z} R) I
      (ComplexShape.down ℕ) (rightEnvelopingCoefficientComplex R L N) n

/-- The actual projective CE cohomology computes ground-linear maps out
of the independently defined canonical balanced Tor object. -/
def projectiveCoefficientCohomologyIsoTorHom (n : ℕ) :
    (leftCoefficientCochainComplex R L M).homology n ≅
      ModuleCat.of R (projectiveDualityTor R L N n →ₗ[R] I) :=
  projectiveCoefficientDualCohomologyIso R L N I n ≪≫
    (((linearYoneda R (ModuleCat.{max u v w z} R)).obj I).mapIso
      (projectiveRightCoefficientHomologyIsoTorAt.{u, v, z, w} R L N n).op).symm ≪≫
    (ModuleCat.homLinearEquiv (S := R) :
      (projectiveDualityTor R L N n ⟶ I) ≃ₗ[R] (projectiveDualityTor R L N n →ₗ[R] I)).toModuleIso

/-- Native enveloping Ext with actual Hom coefficients is the ground
linear dual of canonical balanced Tor, for arbitrary right coefficients. -/
def projectiveExtIsoTorHom (n : ℕ) :
    leftEnvelopingExt R L M n ≅ ModuleCat.of R (projectiveDualityTor R L N n →ₗ[R] I) :=
  (leftCoefficientHomologyIsoExtOfProjective R L M n).symm ≪≫
    projectiveCoefficientCohomologyIsoTorHom R L N I n

/-- The comparison sends the existing cohomology-to-Ext image to the
same ground-linear functional determined by signed CE duality. -/
@[reassoc]
theorem projectiveExtIsoTorHom_comp_cohomology (n : ℕ) :
    (leftCoefficientHomologyIsoExtOfProjective R L M n).hom ≫
      (projectiveExtIsoTorHom R L N I n).hom =
        (projectiveCoefficientCohomologyIsoTorHom R L N I n).hom := by
  change (leftCoefficientHomologyIsoExtOfProjective R L M n).hom ≫
    ((leftCoefficientHomologyIsoExtOfProjective R L M n).inv ≫
      (projectiveCoefficientCohomologyIsoTorHom R L N I n).hom) = _
  rw [Iso.hom_inv_id_assoc]

/-- A nonzero actual ground-linear Tor functional detects a nonzero
native Ext class through the constructed comparison. -/
theorem projectiveExtIsoTorHom_inv_nonzero (n : ℕ)
    (f : projectiveDualityTor R L N n →ₗ[R] I) (hf : f ≠ 0) :
    (projectiveExtIsoTorHom R L N I n).inv f ≠ 0 := by
  intro h
  let e := (projectiveExtIsoTorHom R L N I n).toLinearEquiv
  have h' := congrArg e h
  change e (e.symm f) = e 0 at h'
  rw [LinearEquiv.apply_symm_apply, e.map_zero] at h'
  exact hf h'

end ChevalleyEilenberg
