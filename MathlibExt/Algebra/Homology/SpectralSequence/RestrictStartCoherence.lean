/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.RestrictStart

/-! # Identity and composition of starting-page restriction

Starting-page restriction retains the original page complexes and successor
homology isomorphisms. Restricting twice therefore gives the same native spectral
sequence and the same native morphisms as restricting directly to the final
starting page. These equations concern the actual restriction functors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ r₁ r₂ : ℤ}

/-- Restriction to the original starting page retains the original spectral sequence. -/
@[simp]
theorem restrictStart_self (E : SpectralSequence C c r₀) :
    E.restrictStart (r₁ := r₀) le_rfl = E := rfl

/-- Two successive restrictions retain exactly the direct final restriction. -/
@[simp]
theorem restrictStart_trans (E : SpectralSequence C c r₀)
    (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    (E.restrictStart h₀₁).restrictStart h₁₂ =
      E.restrictStart (h₀₁.trans h₁₂) := rfl

/-- Restriction to the same starting page retains each original native morphism. -/
@[simp]
theorem restrictStartMap_self {E F : SpectralSequence C c r₀} (φ : E ⟶ F) :
    restrictStartMap (r₁ := r₀) φ le_rfl = φ := by
  ext r hr
  rfl

/-- Successive restrictions use the same page components as direct restriction. -/
@[simp]
theorem restrictStartMap_trans {E F : SpectralSequence C c r₀} (φ : E ⟶ F)
    (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    restrictStartMap (restrictStartMap φ h₀₁) h₁₂ =
      restrictStartMap φ (h₀₁.trans h₁₂) := by
  ext r hr
  rfl

/-- The same-start restriction functor is the identity functor. -/
@[simp]
theorem restrictStartFunctor_self :
    restrictStartFunctor (C := C) (c := c) (r₀ := r₀) (r₁ := r₀) le_rfl =
      𝟭 (SpectralSequence C c r₀) := rfl

/-- The native restriction functors compose by transitivity of their actual bounds. -/
@[simp]
theorem restrictStartFunctor_trans (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    restrictStartFunctor (C := C) (c := c) h₀₁ ⋙ restrictStartFunctor h₁₂ =
      restrictStartFunctor (h₀₁.trans h₁₂) := rfl

end CategoryTheory.SpectralSequence

