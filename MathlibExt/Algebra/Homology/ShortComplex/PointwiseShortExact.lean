/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Native pointwise certification of a short exact sequence of diagrams

The original component short exactness gives pointwise Mono/Epi and native
kernel forks. Evaluations jointly reflect the original kernel-cone limit.
This earns short exactness of the ORIGINAL natural-transformations sequence,
with independent indexing and object/morphism universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uJ vJ

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
    {J : Type uJ} [Category.{vJ} J]

/-- Original component short exactness certifies the same natural-transformation sequence. -/
theorem shortExact_of_evaluations (S : ShortComplex (J ⥤ C))
    (hS : ∀ j : J, (S.map ((evaluation J C).obj j)).ShortExact) : S.ShortExact where
  mono_f := by
    letI : ∀ j : J, Mono (S.f.app j) := fun j => (hS j).mono_f
    exact NatTrans.mono_of_mono_app S.f
  epi_g := by
    letI : ∀ j : J, Epi (S.g.app j) := fun j => (hS j).epi_g
    exact NatTrans.epi_of_epi_app S.g
  exact := by
    apply exact_of_f_is_kernel
    apply evaluationJointlyReflectsLimits
    intro j
    refine (KernelFork.isLimitMapConeEquiv (KernelFork.ofι S.f S.zero)
      ((evaluation J C).obj j)).symm ?_
    exact (hS j).fIsKernel

end CategoryTheory.ShortComplex
