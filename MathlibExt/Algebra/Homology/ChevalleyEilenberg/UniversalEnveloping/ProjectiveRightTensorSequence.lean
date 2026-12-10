/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveTorCoefficientNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientFunctor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Short exact right coefficients and projective CE homology

The exterior powers of a projective Lie module are projective, hence
flat, over the ground ring. Exact scalar restriction and the actual
exterior tensor term therefore preserve short exact sequences of
arbitrary right enveloping coefficients. Lifting the coefficient carrier
only supplies common-universe coordinates; its tensor cancellation is
natural and retains the original exterior-first tensor term.

The resulting short exact sequence of the original signed CE complexes
has the native homology connecting maps and all three exactness positions.
The projective CE/Tor comparison transports these connecting maps to the
canonical balanced Tor values. No coefficient flatness or projectivity
is required, and no identification with a separate derived connecting
construction is claimed.
-/

@[expose] public section
noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L]

local notation "U" => UniversalEnvelopingAlgebra R L

/-- Right enveloping coefficient restriction retains addition of maps. -/
instance rightCoefficientsFunctor_additive : (rightCoefficientsFunctor R L).Additive where
  map_add g h := by apply LieModuleHom.ext; intro m; rfl

/-- The original CE complex, as a functor of arbitrary right enveloping
coefficients. The Lie action is the original negative generator action. -/
abbrev rightEnvelopingCoefficientComplexFunctor :
    ModuleCat.{w} Uᵐᵒᵖ ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  rightCoefficientsFunctor R L ⋙ coefficientComplexFunctor R L

/-- Ground scalar restriction, carrier lift and tensor with the actual
exterior power give the degreewise coefficient functor. -/
abbrev rightCoefficientTensorTermFunctor (n : ℕ) :
    ModuleCat.{w} Uᵐᵒᵖ ⥤ ModuleCat.{max u v w} R :=
  ModuleCat.restrictScalars (algebraMap R Uᵐᵒᵖ) ⋙
    ModuleCat.uliftFunctor.{max u v, w} R ⋙
      tensorLeft (ModuleCat.of R (⋀[R]^n L) : ModuleCat.{max u v w} R)

/-- Removing the coefficient carrier lift gives the actual degreewise
CE tensor term, naturally in every right enveloping morphism. -/
def rightCoefficientTensorTermIso (n : ℕ) :
    rightCoefficientTensorTermFunctor R L n ≅
      rightEnvelopingCoefficientComplexFunctor R L ⋙
        HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.down ℕ) n :=
  NatIso.ofComponents
    (fun N => (TensorProduct.congr (LinearEquiv.refl R (⋀[R]^n L))
      (ULift.moduleEquiv : ULift.{max u v} N ≃ₗ[R] rightCoefficients R L N)).toModuleIso) (by
        intro N N' g
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro x m
        change TensorProduct.congr (LinearEquiv.refl R (⋀[R]^n L))
            (ULift.moduleEquiv : ULift.{max u v} N' ≃ₗ[R] rightCoefficients R L N')
            (TensorProduct.map (LinearMap.id : (⋀[R]^n L) →ₗ[R] (⋀[R]^n L))
              ((ModuleCat.uliftFunctor.{max u v, w} R).map
                ((ModuleCat.restrictScalars (algebraMap R Uᵐᵒᵖ)).map g)).hom (x ⊗ₜ[R] m)) =
          ((coefficientComplexMap R L (rightCoefficients R L N)
            (rightCoefficientsMap R L g)).f n).hom
              (TensorProduct.congr (LinearEquiv.refl R (⋀[R]^n L))
                (ULift.moduleEquiv : ULift.{max u v} N ≃ₗ[R] rightCoefficients R L N)
                (x ⊗ₜ[R] m))
        rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
          coefficientComplexMap_f_tmul]
        rfl)

section Projective

variable [Module.Projective R L]

local instance rightCoefficientCommonTensor_additive (Q : ModuleCat.{max u v w} Uᵐᵒᵖ) :
    (ModuleCat.BalancedTensor.functor R U Q : ModuleCat.{max u v w} U ⥤
      ModuleCat.{max u v w} R).Additive := ModuleCat.BalancedTensor.additive R U Q

instance rightCoefficientTensorTermFunctor_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (rightCoefficientTensorTermFunctor R L n) := by
  unfold rightCoefficientTensorTermFunctor
  infer_instance

instance rightCoefficientTensorTermFunctor_preservesFiniteColimits (n : ℕ) :
    PreservesFiniteColimits (rightCoefficientTensorTermFunctor R L n) := by
  unfold rightCoefficientTensorTermFunctor
  infer_instance

instance rightEnvelopingCoefficientComplexFunctor_eval_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (rightEnvelopingCoefficientComplexFunctor R L ⋙
      HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.down ℕ) n) :=
  preservesFiniteLimits_of_natIso (rightCoefficientTensorTermIso R L n)

instance rightEnvelopingCoefficientComplexFunctor_eval_preservesFiniteColimits (n : ℕ) :
    PreservesFiniteColimits (rightEnvelopingCoefficientComplexFunctor R L ⋙
      HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.down ℕ) n) :=
  preservesFiniteColimits_of_natIso (rightCoefficientTensorTermIso R L n)

/-- The actual coefficient sequence of signed CE chain complexes. -/
abbrev projectiveRightCoefficientSequence (S : ShortComplex (ModuleCat.{w} Uᵐᵒᵖ)) :
    ShortComplex (ChainComplex (ModuleCat.{max u v w} R) ℕ) :=
  S.map (rightEnvelopingCoefficientComplexFunctor R L)

/-- Exterior projectivity, rather than coefficient flatness, makes every
short exact right coefficient sequence short exact on the native CE chains. -/
theorem projectiveRightCoefficientSequence_shortExact
    (S : ShortComplex (ModuleCat.{w} Uᵐᵒᵖ)) (hS : S.ShortExact) :
    (projectiveRightCoefficientSequence R L S).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  letI := hS.mono_f
  letI := hS.epi_g
  change (S.map (rightEnvelopingCoefficientComplexFunctor R L ⋙
    HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.down ℕ) n)).ShortExact
  exact hS.map _

/-- The native connecting map from quotient-coefficient homology in
positive degree to submodule-coefficient homology in the preceding degree. -/
def projectiveRightCoefficientConnecting (S : ShortComplex (ModuleCat.{w} Uᵐᵒᵖ))
    (hS : S.ShortExact) (n : ℕ) :
    (rightEnvelopingCoefficientComplex R L S.X₃).homology (n + 1) ⟶
      (rightEnvelopingCoefficientComplex R L S.X₁).homology n :=
  (projectiveRightCoefficientSequence_shortExact R L S hS).δ (n + 1) n
    (ComplexShape.down_mk _ _ rfl)

/-- The incoming homology map is killed by the native connecting map. -/
@[reassoc]
theorem projectiveRightCoefficientConnecting_comp_incoming
    (S : ShortComplex (ModuleCat.{w} Uᵐᵒᵖ)) (hS : S.ShortExact) (n : ℕ) :
    HomologicalComplex.homologyMap
        (coefficientComplexMap R L (rightCoefficients R L S.X₂)
          (rightCoefficientsMap R L S.g)) (n + 1) ≫
      projectiveRightCoefficientConnecting R L S hS n = 0 :=
  (projectiveRightCoefficientSequence_shortExact R L S hS).comp_δ (n + 1) n
    (ComplexShape.down_mk _ _ rfl)

/-- The native connecting map is killed by the outgoing homology map. -/
@[reassoc]
theorem projectiveRightCoefficientConnecting_comp_outgoing
    (S : ShortComplex (ModuleCat.{w} Uᵐᵒᵖ)) (hS : S.ShortExact) (n : ℕ) :
    projectiveRightCoefficientConnecting R L S hS n ≫
      HomologicalComplex.homologyMap
        (coefficientComplexMap R L (rightCoefficients R L S.X₁)
          (rightCoefficientsMap R L S.f)) n = 0 :=
  (projectiveRightCoefficientSequence_shortExact R L S hS).δ_comp (n + 1) n
    (ComplexShape.down_mk _ _ rfl)

/-- Exactness at quotient-coefficient homology in positive degree. -/
theorem projectiveRightCoefficientHomology_exact_quotient
    (S : ShortComplex (ModuleCat.{w} Uᵐᵒᵖ)) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap
        (coefficientComplexMap R L (rightCoefficients R L S.X₂)
          (rightCoefficientsMap R L S.g)) (n + 1))
      (projectiveRightCoefficientConnecting R L S hS n)
      (projectiveRightCoefficientConnecting_comp_incoming R L S hS n)).Exact :=
  (projectiveRightCoefficientSequence_shortExact R L S hS).homology_exact₃ (n + 1) n
    (ComplexShape.down_mk _ _ rfl)

/-- Exactness at submodule-coefficient homology after the connecting map. -/
theorem projectiveRightCoefficientHomology_exact_submodule
    (S : ShortComplex (ModuleCat.{w} Uᵐᵒᵖ)) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk
      (projectiveRightCoefficientConnecting R L S hS n)
      (HomologicalComplex.homologyMap
        (coefficientComplexMap R L (rightCoefficients R L S.X₁)
          (rightCoefficientsMap R L S.f)) n)
      (projectiveRightCoefficientConnecting_comp_outgoing R L S hS n)).Exact :=
  (projectiveRightCoefficientSequence_shortExact R L S hS).homology_exact₁ (n + 1) n
    (ComplexShape.down_mk _ _ rfl)

/-- Exactness at middle-coefficient homology in every degree. -/
theorem projectiveRightCoefficientHomology_exact_middle
    (S : ShortComplex (ModuleCat.{w} Uᵐᵒᵖ)) (hS : S.ShortExact) (n : ℕ) :
    ((projectiveRightCoefficientSequence R L S).map
      (HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R)
        (ComplexShape.down ℕ) n)).Exact :=
  (projectiveRightCoefficientSequence_shortExact R L S hS).homology_exact₂ n

/-- Transport of the actual CE connecting map to the independently
computed canonical balanced Tor values in the common carrier universe. -/
def projectiveRightTorConnectingAt
    (S : ShortComplex (ModuleCat.{max u v w} Uᵐᵒᵖ)) (hS : S.ShortExact) (n : ℕ) :
    ((ModuleCat.BalancedTensor.functor R U S.X₃ : ModuleCat.{max u v w} U ⥤
      ModuleCat.{max u v w} R).leftDerived (n + 1)).obj
        (liftedEnvelopingTrivial.{u, v, max u v w} R L) ⟶
    ((ModuleCat.BalancedTensor.functor R U S.X₁ : ModuleCat.{max u v w} U ⥤
      ModuleCat.{max u v w} R).leftDerived n).obj
        (liftedEnvelopingTrivial.{u, v, max u v w} R L) :=
  (projectiveRightCoefficientHomologyIsoTorAt.{u, v, 0, w} R L S.X₃ (n + 1)).inv ≫
    projectiveRightCoefficientConnecting R L S hS n ≫
      (projectiveRightCoefficientHomologyIsoTorAt.{u, v, 0, w} R L S.X₁ n).hom

end Projective

end ChevalleyEilenberg
