/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SetFamily.PartiteHypergraph

/-! The single edge on the two labelled parts has matching and cover number one. -/

namespace SetFamily

private def edge : Finset (Fin 2) := {0, 1}
private def sample : Finset (Finset (Fin 2)) := {edge}

example : IsPartiteUniform sample (id : Fin 2 → Fin 2) := by
  intro e he i
  have hs : e = edge := Finset.mem_singleton.1 he
  subst e
  refine ⟨i, ⟨?_, rfl⟩, fun j hj => hj.2⟩
  fin_cases i <;> simp [edge]

-- Assigning both vertices to the single label violates uniqueness, not existence.
example : ¬ IsPartiteUniform sample (fun _ => (0 : Fin 1)) := by
  intro h
  obtain ⟨v, -, huniq⟩ := h edge (Finset.mem_singleton_self _) 0
  have h0 : (0 : Fin 2) = v := huniq 0 ⟨by simp [edge], rfl⟩
  have h1 : (1 : Fin 2) = v := huniq 1 ⟨by simp [edge], rfl⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm)

example : matchingNumber sample = 1 := by
  apply matchingNumber_eq_one_of_nonempty_intersecting
  · exact ⟨edge, Finset.mem_singleton_self _⟩
  · intro a ha b hb hne
    exact (hne ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm)).elim

example : vertexCoverNumber sample = 1 := by
  have hC : IsVertexCover sample ({0} : Finset (Fin 2)) := by
    intro e he
    have hs : e = edge := Finset.mem_singleton.1 he
    subst e
    exact ⟨0, by simp [edge]⟩
  have hm : ∀ D, IsVertexCover sample D → ({0} : Finset (Fin 2)).card ≤ D.card := by
    intro D hD
    obtain ⟨v, hv⟩ := hD edge (Finset.mem_singleton_self _)
    simpa using (Finset.card_pos.2 ⟨v, (Finset.mem_inter.1 hv).1⟩ : 0 < D.card)
  simpa using vertexCoverNumber_eq_card_of_minimal hC hm

end SetFamily
