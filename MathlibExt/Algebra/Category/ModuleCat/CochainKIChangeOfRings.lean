/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.RightAdjointCriterion
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# KI restriction and coextension of module cochain complexes

For a commutative ring map R→S, universal KI preservation by scalar
restriction is equivalent to finite-limit preservation by the actual
scalar-extension left adjoint. This is the categorical exactness criterion,
not an assumed flatness or desired-KI condition.

For an arbitrary ring map, scalar restriction is exact and is left
adjoint to coextension. Thus native coextension preserves integer KI
complexes without any flatness or projectivity condition on S over R.
Mapping a model unit-QI still requires coextension exactness separately;
right-adjoint status alone supplies only its finite-limit preservation.

The common maximum carrier height is the one required by the native
change-of-rings adjunction. Ring object levels remain independent.
-/

@[expose] public noncomputable section

universe uR uS v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ModuleCat

/-- The universal KI scalar-restriction criterion uses the actual native
extension/restriction adjunction at its common maximum carrier height. -/
theorem restrictScalars_preservesCochainKI_iff_extension_left_exact
    {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (f : R →+* S) :
    (restrictScalars.{max v uS, uR, uS} f).PreservesCochainKInjectives ↔
      PreservesFiniteLimits (extendScalars.{uR, uS, max v uS} f) :=
  (extendRestrictScalarsAdj f).
    preservesCochainKInjectives_iff_preservesFiniteLimits_left

section Coextension

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)

local instance coextension_additive : (coextendScalars f).Additive :=
  (restrictCoextendScalarsAdj f).right_adjoint_additive

/-- Exact scalar restriction, as the actual left adjoint of coextension,
earns KI transport for any integer cochain KI complex. -/
theorem coextendScalars_isKInjective
    (J : CochainComplex (ModuleCat.{max v uS} R) ℤ) [J.IsKInjective] :
    (((coextendScalars f).mapHomologicalComplex (.up ℤ)).obj J).IsKInjective :=
  (restrictCoextendScalarsAdj f).isKInjective_map_of_exact_leftAdjoint J

/-- The actual model unit maps to a unit-QI only under the separately
stated right-exactness of coextension. Its KI target is earned from exact
restriction and does not need this additional hypothesis. -/
theorem coextendScalars_mapKInjectiveModel
    [PreservesFiniteColimits (coextendScalars f)]
    {K J : CochainComplex (ModuleCat.{max v uS} R) ℤ}
    (u : K ⟶ J) [QuasiIso u] [J.IsKInjective] :
    QuasiIso (((coextendScalars f).mapHomologicalComplex (.up ℤ)).map u) ∧
      (((coextendScalars f).mapHomologicalComplex (.up ℤ)).obj J).IsKInjective := by
  letI : (coextendScalars f).IsRightAdjoint :=
    (restrictCoextendScalarsAdj f).isRightAdjoint
  constructor
  · infer_instance
  · exact coextendScalars_isKInjective f J

/-- Coextension keeps the same original model-map square by its native
functoriality. Neither a computing-model isomorphism nor its value is a premise. -/
@[reassoc]
theorem coextendScalars_model_square
    {K K' J J' : CochainComplex (ModuleCat.{max v uS} R) ℤ}
    (u : K ⟶ J) (u' : K' ⟶ J') (a : K ⟶ K') (b : J ⟶ J')
    (h : u ≫ b = a ≫ u') :
    ((coextendScalars f).mapHomologicalComplex (.up ℤ)).map u ≫
        ((coextendScalars f).mapHomologicalComplex (.up ℤ)).map b =
      ((coextendScalars f).mapHomologicalComplex (.up ℤ)).map a ≫
        ((coextendScalars f).mapHomologicalComplex (.up ℤ)).map u' := by
  rw [← Functor.map_comp, h, Functor.map_comp]

end Coextension

end ModuleCat
