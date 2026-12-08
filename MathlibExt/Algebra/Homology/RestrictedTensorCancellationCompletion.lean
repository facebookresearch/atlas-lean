/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveScalarExtension
public import MathlibExt.Algebra.Homology.SequentialHolimCoefficientTransformation
public import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientNaturality

/-!
# Native tensor cancellation preserves actual completion comparisons

The existing cancellation M⊗_S(S⊗_R−) ≅ M⊗_R− identifies the two actual
coefficient functors. If M restricted to R is finite projective, the whole
R-input composite is exact and product/limit-preserving. This does not
assert flatness or exactness of the outer S-tensor functor. Native holim
and Milnor coefficient comparisons preserve the same cancellation map.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct

universe uR uS t v

namespace ModuleCat.RestrictedTensorCancellationCompletion

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
  (M : ModuleCat.{t} S)
  [Module.Finite R ((ModuleCat.restrictScalars (algebraMap R S)).obj M)]
  [Module.Projective R ((ModuleCat.restrictScalars (algebraMap R S)).obj M)]

local notation "C" => ModuleCat.{max uS v} R
local notation "D" => ModuleCat.{max uS t v} S
local notation "E" => (ModuleCat.extendScalars (algebraMap R S) : C ⥤ ModuleCat.{max uS v} S)
local notation "B" => ((ModuleCat.tensorBifunctorAt S).obj M : ModuleCat.{max uS v} S ⥤ D)
local notation "Ω" => E ⋙ B
local notation "Ψ" => (ModuleCat.TensorRestriction.functorAt R S M : C ⥤ D)
local notation "c" => ModuleCat.TensorRestriction.cancellationNatIso R S M

/-- Exactness of the whole R-input composite is earned through native
cancellation and finite projectivity of the actual R-restriction. -/
instance composite_preservesFiniteLimits : PreservesFiniteLimits Ω :=
  preservesFiniteLimits_of_natIso c.symm

instance composite_preservesFiniteColimits : PreservesFiniteColimits Ω :=
  preservesFiniteColimits_of_natIso c.symm

/-- The whole composite preserves the actual countable products, without
assuming product preservation of its outer S-tensor factor. -/
instance composite_preservesProducts : PreservesLimitsOfShape (Discrete ℕ) Ω :=
  preservesLimitsOfShape_of_natIso c.symm

instance composite_preservesSequentialLimits : PreservesLimitsOfShape ℕᵒᵖ Ω :=
  preservesLimitsOfShape_of_natIso c.symm

/-- The canonical cancellation keeps its literal homogeneous tensor
formula with the restricted R-action specified by the algebra map. -/
theorem cancellation_tmul (X : C) (m : M) (s : S) (x : X) :
    letI : Module R M := Module.compHom M (algebraMap R S)
    c.hom.app X (m ⊗ₜ[S] (s ⊗ₜ[R] x)) = (s • m) ⊗ₜ[R] x := by
  letI : Module R M := ModuleCat.TensorRestriction.restrictModule R S M
  letI : IsScalarTower R S M := ModuleCat.TensorRestriction.restrictTower R S M
  letI : SMulCommClass R S M := ModuleCat.TensorRestriction.restrictCommute R S M
  exact ModuleCat.TensorRestriction.cancellationLinearEquiv_tmul R S M X m s x

variable (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)
local notation "F" => Ω.mapHomologicalComplex (.up ℤ)
local notation "G" => Ψ.mapHomologicalComplex (.up ℤ)
local notation "t" => c.hom.mapHomologicalComplex (.up ℤ)

/-- The actual two-stage tensor functor and the restricted tensor functor
preserve the same native holim coefficient comparison. -/
@[reassoc]
theorem holim_square :
    t.app (CochainComplex.sequentialHomotopyLimit A) ≫
        CochainComplex.sequentialHomotopyLimitCoefficientMap Ψ A =
      CochainComplex.sequentialHomotopyLimitCoefficientMap Ω A ≫
        CochainComplex.sequentialHomotopyLimitMap (Functor.whiskerLeft A t) :=
  CochainComplex.sequentialHomotopyLimitCoefficientMap_coefficient_transformation Ω Ψ c.hom A

/-- Cancellation retains the original lim¹ injection and finite-homology
edge through the actual coefficient Milnor sequence maps. -/
@[reassoc]
theorem milnor_square (hA : Epi (sequentialDifference A)) (n : ℤ) :
    (sequentialMilnorShortComplex A hA (n - 1) n (by omega)).mapNatTrans c.hom ≫
        HomologicalComplex.SequentialMilnorCoefficients.milnorMap Ψ A hA n =
      HomologicalComplex.SequentialMilnorCoefficients.milnorMap Ω A hA n ≫
        sequentialMilnorShortComplexMap
          (HomologicalComplex.SequentialMilnorCoefficients.difference_epi Ω A hA)
          (HomologicalComplex.SequentialMilnorCoefficients.difference_epi Ψ A hA)
          (Functor.whiskerLeft A t) (n - 1) n (by omega) :=
  HomologicalComplex.SequentialMilnorCoefficients.milnorMap_coefficient_naturality
    Ω Ψ c.hom A hA n

end ModuleCat.RestrictedTensorCancellationCompletion
