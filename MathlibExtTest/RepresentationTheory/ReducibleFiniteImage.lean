/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.ReducibleFiniteImage

open MetaMathlibExt.ReducibleFiniteImage

-- A representation of a finite group with a stable line splits into characters.
example {G : Type} [Group G] [Finite G] (ρ : G →* GL (Fin 2) ℂ) (L : Submodule ℂ (Fin 2 → ℂ))
    (hL1 : Module.finrank ℂ L = 1)
    (hst : ∀ g, ∀ v ∈ L, (ρ g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v ∈ L) :
    ∃ χ₁ χ₂ : G →* ℂˣ, ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ).trace = χ₁ g + χ₂ g := by
  have : Finite ρ.range := Set.finite_range ρ |>.to_subtype
  obtain ⟨χ₁, χ₂, _, h⟩ := exists_chars_of_reducible ρ L hL1 hst
  exact ⟨χ₁, χ₂, fun g ↦ (h g).2.1⟩
