/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ProjectiveFlatTargetTensor
public import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.RingTheory.Flat.Basic

/-!
# Exact coefficient tensor functors

Tensoring with a flat module preserves finite limits, by the native
injectivity and exactness criteria for linear maps. The canonical
right-exact coefficient functor supplies finite colimits. These give
the native homology-preservation interface needed for exact-sequence
connecting maps, including the canonical tensor functors in independently
chosen scalar and carrier universes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v w

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- A flat coefficient preserves finite limits in the heterogeneous coefficient tensor functor. -/
theorem coefficientTensor_preservesFiniteLimits (M : ModuleCat.{w} R) [Module.Flat R M] :
    PreservesFiniteLimits ((tensorBifunctorAt.{u, w, v} R).obj M) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro S hS
  constructor
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (S.f.hom.lTensor M) (S.g.hom.lTensor M)
    exact Module.Flat.lTensor_exact M
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (S.f.hom.lTensor M)
    exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom hS.moduleCat_injective_f

/-- A flat heterogeneous coefficient preserves all native short-complex homology. -/
theorem coefficientTensor_preservesHomology (M : ModuleCat.{w} R) [Module.Flat R M] :
    ((tensorBifunctorAt.{u, w, max u v} R).obj M).PreservesHomology := by
  letI : PreservesFiniteLimits ((tensorBifunctorAt.{u, w, max u v} R).obj M) :=
    coefficientTensor_preservesFiniteLimits M
  letI : PreservesFiniteColimits ((tensorBifunctorAt.{u, w, max u v} R).obj M) :=
    projectiveCoefficientTensor_preservesFiniteColimits.{u, w, v} R M
  infer_instance

/-- The canonical universe module left-tensor functor is left exact for a flat module. -/
theorem universeTensorLeft_preservesFiniteLimits
    (M : ModuleCat.{max u v} R) [Module.Flat R M] : PreservesFiniteLimits (tensorLeft M) := by
  change PreservesFiniteLimits ((tensorBifunctorAt.{u, max u v, max u v} R).obj M)
  exact coefficientTensor_preservesFiniteLimits M

/-- The canonical universe module right-tensor functor is left exact for a flat module. -/
theorem universeTensorRight_preservesFiniteLimits
    (M : ModuleCat.{max u v} R) [Module.Flat R M] : PreservesFiniteLimits (tensorRight M) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro S hS
  constructor
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (S.f.hom.rTensor M) (S.g.hom.rTensor M)
    exact Module.Flat.rTensor_exact M
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (S.f.hom.rTensor M)
    exact Module.Flat.rTensor_preserves_injective_linearMap S.f.hom hS.moduleCat_injective_f

/-- The canonical left tensor by a flat module preserves native homology. -/
theorem universeTensorLeft_preservesHomology
    (M : ModuleCat.{max u v} R) [Module.Flat R M] : (tensorLeft M).PreservesHomology := by
  letI : PreservesFiniteLimits (tensorLeft M) := universeTensorLeft_preservesFiniteLimits M
  letI : MonoidalClosed (ModuleCat.{max u v} R) :=
    ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
  infer_instance

/-- The canonical right tensor by a flat module preserves native homology. -/
theorem universeTensorRight_preservesHomology
    (M : ModuleCat.{max u v} R) [Module.Flat R M] : (tensorRight M).PreservesHomology := by
  letI : PreservesFiniteLimits (tensorRight M) := universeTensorRight_preservesFiniteLimits M
  letI : MonoidalClosed (ModuleCat.{max u v} R) :=
    ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
  infer_instance

end ModuleCat
