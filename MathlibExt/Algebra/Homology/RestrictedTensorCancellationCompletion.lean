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
# Tensor cancellation and completion comparisons

For an R-algebra S and an S-module M, tensor cancellation identifies
M ⊗_S (S ⊗_R X) with M ⊗_R X by sending m ⊗ (s ⊗ x)
to (s • m) ⊗ x. If M is finite projective after restriction to R,
this composite is exact and preserves countable products and sequential
limits, even when M is not flat over S.

Cancellation commutes with the sequential homotopy-limit coefficient
comparison and the maps of the Milnor short exact sequence.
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

/-- The composite preserves finite limits when M is finite projective over R. -/
instance composite_preservesFiniteLimits : PreservesFiniteLimits Ω :=
  preservesFiniteLimits_of_natIso c.symm

instance composite_preservesFiniteColimits : PreservesFiniteColimits Ω :=
  preservesFiniteColimits_of_natIso c.symm

/-- The composite preserves countable products when M is finite projective over R. -/
instance composite_preservesProducts : PreservesLimitsOfShape (Discrete ℕ) Ω :=
  preservesLimitsOfShape_of_natIso c.symm

instance composite_preservesSequentialLimits : PreservesLimitsOfShape ℕᵒᵖ Ω :=
  preservesLimitsOfShape_of_natIso c.symm

/-- Tensor cancellation sends m ⊗ (s ⊗ x) to (s • m) ⊗ x. -/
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

/-- Tensor cancellation commutes with the homotopy-limit coefficient comparison. -/
@[reassoc]
theorem holim_square :
    t.app (CochainComplex.sequentialHomotopyLimit A) ≫
        CochainComplex.sequentialHomotopyLimitCoefficientMap Ψ A =
      CochainComplex.sequentialHomotopyLimitCoefficientMap Ω A ≫
        CochainComplex.sequentialHomotopyLimitMap (Functor.whiskerLeft A t) :=
  CochainComplex.sequentialHomotopyLimitCoefficientMap_coefficient_transformation Ω Ψ c.hom A

/-- Tensor cancellation commutes with the coefficient maps of the Milnor sequence. -/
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
