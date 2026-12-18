/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PenultsOfTak.SnakePenult

/-! # Exact sizes of snake penults in all four cardinality cases -/

open MetaMathlibExt

example : ∃ S : Finset (Fin 6 × Fin 6), placementPenult takHasRoad S ∧ S.card = 18 := by
  obtain ⟨S, h, _, _, _, h₀⟩ := impartialTak_exists_snake_penult (n := 6) (hn := by decide)
  have hc := h₀ (by decide)
  exact ⟨S, h, by omega⟩

example : ∃ S : Finset (Fin 7 × Fin 7), placementPenult takHasRoad S ∧ S.card = 23 := by
  obtain ⟨S, h, h₁, _⟩ := impartialTak_exists_snake_penult (n := 7) (hn := by decide)
  have hc := h₁ (Or.inl (by decide))
  exact ⟨S, h, by omega⟩

example : ∃ S : Finset (Fin 8 × Fin 8), placementPenult takHasRoad S ∧ S.card = 28 := by
  obtain ⟨S, h, _, h₂, _⟩ := impartialTak_exists_snake_penult (n := 8) (hn := by decide)
  have hc := h₂ (Or.inl (by decide))
  exact ⟨S, h, by omega⟩

example : ∃ S : Finset (Fin 11 × Fin 11), placementPenult takHasRoad S ∧ S.card = 57 := by
  obtain ⟨S, h, _, _, h₅, _⟩ := impartialTak_exists_snake_penult (n := 11) (hn := by decide)
  have hc := h₅ (by decide)
  exact ⟨S, h, by omega⟩
