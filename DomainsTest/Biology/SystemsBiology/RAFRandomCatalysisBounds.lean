/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RAFRandomCatalysisBounds

/-! Tests distinguish mutual catalysis without loops from a single unsupported reaction. -/

open ElementaryCatalysis

example : HasRAF (fun e : Bool × Bool => e.1 != e.2) := by
  refine ⟨Set.univ, ⟨true, trivial⟩, fun v _ => ⟨!v, trivial, ?_⟩⟩
  cases v <;> rfl

example : ¬ HasRAF (fun e : Bool × Bool => !e.1 && e.2) := by
  rintro ⟨s, ⟨v, hv⟩, h⟩
  obtain ⟨u, hu, huv⟩ := h v hv
  obtain ⟨w, _, hwu⟩ := h u hu
  cases u <;> simp_all

example (p : unitInterval) : rafProbability 0 p = 0 := by
  have h : {ω : Fin 0 × Fin 0 → Bool | HasRAF ω} = ∅ := by
    ext ω
    constructor
    · rintro ⟨s, ⟨v, _⟩, _⟩
      exact Fin.elim0 v
    · intro hω
      exact hω.elim
  simp [rafProbability, h]
