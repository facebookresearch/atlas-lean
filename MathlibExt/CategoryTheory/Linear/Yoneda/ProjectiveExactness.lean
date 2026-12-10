/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Linear.Yoneda.Limits
public import Mathlib.CategoryTheory.Abelian.Projective.Basic

/-!
# Exact represented linear Hom for projective objects

In an abelian `R`-linear category, a projective object `X` makes
`Hom(X,-) : C → ModuleCat R` preserve epimorphisms. A preimage of
`f : X → Z` along an epimorphism `Y → Z` is the native projective lift.
The represented linear functor already preserves kernels, so it preserves
homology and finite colimits as well as finite limits.

The scalar ring and the object and morphism universes of the category are
independent. No projectivity of the varying coefficient objects is needed.
-/

@[expose] public section

noncomputable section

universe r u v

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

variable (R : Type r) [Ring R]
  (C : Type u) [Category.{v} C] [Abelian C] [Linear R C]
  (X : C) [Projective X]

/-- A represented linear Hom functor at a projective object preserves
epimorphisms by the actual projective factorization map. -/
instance preservesEpimorphisms_linearCoyoneda_projective :
    ((linearCoyoneda R C).obj (op X)).PreservesEpimorphisms where
  preserves {Y Z} f hf := by
    apply (ModuleCat.epi_iff_surjective _).2
    intro g
    exact ⟨Projective.factorThru g f, Projective.factorThru_comp g f⟩

/-- Kernel preservation and the projective lift make represented linear
Hom preserve homology, with arbitrary varying coefficients. -/
instance preservesHomology_linearCoyoneda_projective :
    ((linearCoyoneda R C).obj (op X)).PreservesHomology := by
  apply Functor.preservesHomology_of_preservesEpis_and_kernels

/-- The represented linear Hom functor of a projective object preserves
finite colimits. -/
instance preservesFiniteColimits_linearCoyoneda_projective :
    PreservesFiniteColimits ((linearCoyoneda R C).obj (op X)) := by
  apply Functor.preservesFiniteColimits_of_preservesHomology

/-- A short exact coefficient sequence remains short exact under linear
Hom from the projective object. -/
theorem linearCoyoneda_projective_map_shortExact (S : ShortComplex C) (hS : S.ShortExact) :
    (S.map ((linearCoyoneda R C).obj (op X))).ShortExact := by
  letI := hS.mono_f
  letI := hS.epi_g
  exact hS.map _

end CategoryTheory
