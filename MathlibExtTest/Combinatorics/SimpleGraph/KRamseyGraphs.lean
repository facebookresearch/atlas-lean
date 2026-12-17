/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.KRamseyGraphs
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeFive

/-! # Tests for K-Ramsey graphs and bipartite K-Ramsey graphs -/

namespace MathlibExtTest.KRamseyGraphs

open SimpleGraph WantedExt.TheoryOfComputation.KRamseyGraphsWanted

-- The two specified types are the defining subtypes.
example (N K : ℕ) : (kRamseyGraph N K false).val =
    {G : SimpleGraph (Fin N) // G.CliqueFree K ∧ Gᶜ.CliqueFree K} := rfl

example (N K : ℕ) : (kRamseyGraph N K true).val =
    {E : Fin N → Fin N → Prop // ∀ S T : Finset (Fin N), S.card = K → T.card = K →
      (∃ s ∈ S, ∃ t ∈ T, E s t) ∧ (∃ s ∈ S, ∃ t ∈ T, ¬ E s t)} := rfl

-- Some graph on five vertices has neither a triangle nor three pairwise non-adjacent vertices,
-- since the Ramsey number `R(3, 3)` is six.
example : Nonempty (kRamseyGraph 5 3 false).val := by
  have h : ¬ classicalRamsey 3 3 5 := by
    intro h
    have hle : graphRamsey 3 3 ≤ 5 := Nat.sInf_le h
    rw [graphRamsey_three_three] at hle
    omega
  have h' : ∃ G : SimpleGraph (Fin 5), G.CliqueFree 3 ∧ Gᶜ.CliqueFree 3 := by
    simpa [classicalRamsey, ← not_cliqueFree_iff_top_isContained] using h
  obtain ⟨G, h₁, h₂⟩ := h'
  exact ⟨⟨G, h₁, h₂⟩⟩

-- With fewer vertices than `K`, the empty graph qualifies.
example : Nonempty (kRamseyGraph 2 3 false).val :=
  ⟨⟨⊥, cliqueFree_of_card_lt (by simp), cliqueFree_of_card_lt (by simp)⟩⟩

-- No graph qualifies for `K = 0`: the empty set is a clique on no vertices.
example (N : ℕ) : IsEmpty (kRamseyGraph N 0 false).val :=
  ⟨fun G => not_cliqueFree_zero G.2.1⟩

-- Equality across two sides of two vertices has an edge and a nonedge between the full sides.
example : Nonempty (kRamseyGraph 2 2 true).val :=
  ⟨⟨fun s t => s = t, by decide⟩⟩

-- For `K = 1` and a nonempty side, no relation qualifies: one pair cannot be both an edge and a
-- nonedge.
example : IsEmpty (kRamseyGraph 1 1 true).val :=
  ⟨fun E => by
    obtain ⟨⟨s, hs, t, ht, h⟩, ⟨s', hs', t', ht', h'⟩⟩ := E.2 {0} {0} rfl rfl
    simp only [Finset.mem_singleton] at hs ht hs' ht'
    subst hs ht hs' ht'
    exact h' h⟩

end MathlibExtTest.KRamseyGraphs
