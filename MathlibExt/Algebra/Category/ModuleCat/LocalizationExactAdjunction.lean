/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.RingTheory.Flat.Localization
public import MathlibExt.Algebra.Homology.Homotopy.ExactRightAdjointKInjective

/-!
# Exact localization extension and unbounded K-injective restriction

The native extension-of-scalars adjunction uses the restricted regular module
of the target ring. Its integer-linear carrier is not a new module model: the
identity identifies it with the algebra's native module structure. Localization
flatness therefore proves exactness of the actual native extension functor.

The common carrier universe is `max v uS`, as required by the native adjunction.
For a localization of the integers both ring universes are zero, so the module
carrier universe remains arbitrary. No flatness of an input module is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR uS v

namespace ModuleCat

variable {R : Type uR} [CommRing R] {S : Type uS} [CommRing S]
  [Algebra R S] (p : Submonoid R) [IsLocalization p S]

private instance localizationExtension_additive :
    (extendScalars.{uR, uS, max v uS} (algebraMap R S)).Additive :=
  (show extendScalars.{uR, uS, max v uS} (algebraMap R S) ⊣
      restrictScalars.{max v uS} (algebraMap R S) from
    extendRestrictScalarsAdj (algebraMap R S)).left_adjoint_additive

/-- The restricted regular module in native extension of scalars has the
canonical algebra module structure, via the identity on its carrier. -/
def restrictedRegularModuleLinearEquiv :
    ((restrictScalars (algebraMap R S)).obj (of S S)) ≃ₗ[R] S where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    change (algebraMap R S r) * s = r • s
    rw [Algebra.smul_def]

/-- Localization flatness gives exactness of the actual native extension of
scalars, on modules in the native adjunction's common carrier universe. -/
theorem localization_extendScalars_map_exact
    (T : ShortComplex (ModuleCat.{max v uS} R)) (hT : T.Exact) :
    (T.map (extendScalars.{uR, uS, max v uS} (algebraMap R S))).Exact := by
  let N := (restrictScalars (algebraMap R S)).obj (of S S)
  letI : Module.Flat R S := IsLocalization.flat S p
  letI : Module.Flat R N :=
    Module.Flat.of_linearEquiv (restrictedRegularModuleLinearEquiv (R := R) (S := S))
  rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
  change Function.Exact (T.f.hom.lTensor N) (T.g.hom.lTensor N)
  exact Module.Flat.lTensor_exact N hT

/-- The localization left adjoint is left exact, earned from native tensor
exactness rather than supplied as a hypothesis. -/
theorem localization_extendScalars_preservesFiniteLimits :
    PreservesFiniteLimits (extendScalars.{uR, uS, max v uS} (algebraMap R S)) := by
  have h := ((Functor.exact_tfae
    (extendScalars.{uR, uS, max v uS} (algebraMap R S))).out 2 4).mp
      (localization_extendScalars_map_exact (S := S) p)
  exact h.1

/-- Restriction from a localization preserves unbounded K-injective cochain
complexes, through the native extension/restriction adjunction. -/
theorem localization_restrictScalars_isKInjective
    (I : CochainComplex (ModuleCat.{max v uS} S) ℤ) [I.IsKInjective] :
    (((restrictScalars.{max v uS} (algebraMap R S)).mapHomologicalComplex
      (.up ℤ)).obj I).IsKInjective := by
  letI : PreservesFiniteLimits
      (extendScalars.{uR, uS, max v uS} (algebraMap R S)) :=
    localization_extendScalars_preservesFiniteLimits (S := S) p
  exact (show extendScalars.{uR, uS, max v uS} (algebraMap R S) ⊣
      restrictScalars.{max v uS} (algebraMap R S) from
    extendRestrictScalarsAdj (algebraMap R S)).isKInjective_mapCochainComplex I

end ModuleCat
