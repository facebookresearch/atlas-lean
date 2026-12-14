/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ExactResolutionFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The native single injective-resolution functor

When every object is injective, the degree-zero single-complex functor is
an exact injective-resolution functor. Its actual objectwise resolutions
are Mathlib's native `InjectiveResolution.self`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ExactInjectiveResolutionFunctor

variable (C : Type u) [Category.{v} C] [Abelian C] [∀ X : C, Injective X]

/-- The native degree-zero single functor, with its identity unit, resolves
every object in an abelian category whose objects are all injective. -/
def self : ExactInjectiveResolutionFunctor C where
  J := CochainComplex.single₀ C
  additive := inferInstance
  preservesHomology := ((Functor.exact_tfae (CochainComplex.single₀ C)).out 4 3).mp
    ⟨inferInstance, inferInstance⟩
  unit := 𝟙 (CochainComplex.single₀ C)
  injective X p := (InjectiveResolution.self X).injective p
  quasiIso X := (InjectiveResolution.self X).quasiIso

/-- The computed resolution is exactly the native self resolution, including its unit. -/
@[simp]
theorem self_resolution (X : C) :
    (self C).resolution X = InjectiveResolution.self X := rfl

/-- Native self resolutions supply the actual resolution-existence class. -/
instance self_hasInjectiveResolutions : HasInjectiveResolutions C where
  out X := { out := ⟨InjectiveResolution.self X⟩ }

end CategoryTheory.ExactInjectiveResolutionFunctor
