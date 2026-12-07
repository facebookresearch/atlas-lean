/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Native countable limits used by unbounded injective models

Countable products and equalizers give actual limits of countable categories
by the native product/equalizer limit construction. In an abelian category,
the equalizers already exist, so the sequential limits used by the smart
model construction are earned from countable products.

Native preservation of the two countable product diagrams and equalizers
also earns preservation of sequential limits. These are ordinary existence
and functor preservation conditions, with no model or equivalence assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.AbelianCountable

universe u v uD vD

variable {C : Type u} [Category.{v} C] [HasCountableProducts C] [HasEqualizers C]

theorem hasCountableLimits : HasCountableLimits C where
  out J _ _ :=
    { has_limit := fun F => hasLimit_of_equalizer_and_product F }

theorem hasSequentialLimits : HasLimitsOfShape ℕᵒᵖ C := by
  haveI := hasCountableLimits (C := C)
  infer_instance

section Preservation

variable {D : Type uD} [Category.{vD} D] (F : C ⥤ D)
  [PreservesLimitsOfShape WalkingParallelPair F]
  [∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) F]

/-- The native product/equalizer preservation theorem applies to the actual
countable object and arrow products of the inverse sequence. -/
theorem preservesSequentialLimits : PreservesLimitsOfShape ℕᵒᵖ F :=
  preservesLimit_of_preservesEqualizers_and_product F

end Preservation

end CategoryTheory.Limits.AbelianCountable
