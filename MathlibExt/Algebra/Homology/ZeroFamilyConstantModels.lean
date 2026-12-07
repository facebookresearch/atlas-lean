/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroDifferentialFamilyMaps
public import MathlibExt.Algebra.Homology.SequentialConstantAdjunction
public import MathlibExt.Algebra.Homology.SequentialDerivedAdjointModels

/-!
# Actual unbounded constant zero-family system models

The literal constant-system coefficient family has the original zero
differentials in every integer degree. Native constant-system injectivity
and the existing public product chart earn its K-injectivity, with no
boundedness input. Its original native Rlim unit therefore computes the
same actual system complex.

The two original right-adjoint composed units also compute it. The public
derived coefficient-limit comparison and model-homology formula then retain
the original cochain coefficient map on this genuinely unbounded family.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.ZeroFamilyConstantModels

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]

abbrev family (X : ℤ → C) (q : ℤ) : ℕᵒᵖ ⥤ C :=
  (SequentialConstantAdjunction.constant (C := C)).obj (X q)
abbrev complex (X : ℤ → C) := ZeroDifferentialFamily.complex (family X)

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance

section Injective

variable (X : ℤ → C) [∀ q : ℤ, Injective (X q)]

local instance degree_injective (q : ℤ) : Injective ((complex X).X q) :=
  SequentialConstantAdjunction.constant_injective (X q)

local instance complex_isKInjective : (complex X).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (family X)

/-- This is computation of the original unbounded constant-system unit,
not a supplied quasi-isomorphism from a selected replacement. -/
theorem Rlim_unit_isIso : IsIso (AbelianInverseSystemDerivedLimit.unit (complex X)) :=
  AbelianInverseSystemDerivedLimit.unit_isIso_of_isKInjective _

variable {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The original composed left unit computes this actual unbounded model. -/
theorem left_unit_isIso : IsIso ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app (complex X)) :=
  SequentialDerivedAdjointModels.leftUnit_isIso _

theorem right_unit_isIso : IsIso ((SequentialDerivedAdjointComparison.rightUnit (F := F)).app (complex X)) :=
  SequentialDerivedAdjointModels.rightUnit_isIso adj _

/-- The actual native comparison retains precisely its original ordinary
coefficient-limit map on every unbounded model degree. -/
@[reassoc]
theorem comparison_homology_value (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.comparison adj).hom.app
          (DerivedCategory.Q.obj (complex X))) ≫
        (SequentialDerivedAdjointModels.rightHomologyIso adj (complex X) q).hom =
      (SequentialDerivedAdjointModels.leftHomologyIso (F := F) (complex X) q).hom ≫
        homologyMap ((SequentialDerivedAdjointComparison.cochainCoefficientIso adj).hom.app (complex X)) q :=
  SequentialDerivedAdjointModels.homology_model_value adj (complex X) q

end Injective

end CochainComplex.ZeroFamilyConstantModels
