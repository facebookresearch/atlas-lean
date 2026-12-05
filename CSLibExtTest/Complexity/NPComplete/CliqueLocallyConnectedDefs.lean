/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueLocallyConnectedDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CliqueLocallyConnected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open CliqueClawFree (CliqueClawFreeInstance Graph CliqueClawFreeFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CliqueClawFreeInstance) :
    cliqueLocallyConnectedDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueClawFreeFeasible i := by
  simp [cliqueLocallyConnectedDec, bitDecode_bitEncode]

/-- A set with a member adjacent to all its other members induces a connected graph. -/
private theorem induce_connected_of_hub {V : Type*} (G : SimpleGraph V) (s : Set V) (h : V)
    (hs : h ∈ s) (hadj : ∀ x ∈ s, x ≠ h → G.Adj x h) : (G.induce s).Connected := by
  have : Nonempty s := ⟨⟨h, hs⟩⟩
  have r : ∀ x : s, (G.induce s).Reachable x ⟨h, hs⟩ := fun x => by
    by_cases hx : x.1 = h
    · rw [show x = ⟨h, hs⟩ from Subtype.ext hx]
    · exact SimpleGraph.Adj.reachable (by simpa using hadj x.1 x.2 hx)
  exact ⟨fun a b => (r a).trans (r b).symm⟩

/-- The diamond: `K₄` on `0, 1, 2, 3` without the edge `{0, 1}`. -/
private abbrev diamond (K : ℕ) : CliqueClawFreeInstance :=
  (4, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], K)

private theorem diamond_adj (K : ℕ) (u v : Fin 4) :
    (Graph (diamond K)).Adj u v ↔ u ≠ v ∧ ¬ (u = 0 ∧ v = 1) ∧ ¬ (u = 1 ∧ v = 0) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The diamond is locally connected: the neighbourhoods of `0` and `1` are the edge `{2, 3}`,
and in the neighbourhoods of `2` and `3` the other one of `2, 3` is adjacent to everything. -/
private theorem diamond_locallyConnected (K : ℕ) (v : Fin 4) :
    ((Graph (diamond K)).induce ((Graph (diamond K)).neighborSet v)).Connected := by
  have hub : ∀ h : Fin 4, (Graph (diamond K)).Adj v h →
      (∀ x : Fin 4, (Graph (diamond K)).Adj v x → x ≠ h → (Graph (diamond K)).Adj x h) →
      ((Graph (diamond K)).induce ((Graph (diamond K)).neighborSet v)).Connected :=
    fun h hv hx => induce_connected_of_hub _ _ h hv fun x hx' hne => hx x hx' hne
  simp only [diamond_adj] at hub
  fin_cases v
  · exact hub 2 (by decide) (by decide)
  · exact hub 2 (by decide) (by decide)
  · exact hub 3 (by decide) (by decide)
  · exact hub 2 (by decide) (by decide)

/-- The diamond is a well-formed locally connected instance with the triangle `{0, 2, 3}`:
accepted with `K = 3`. -/
example : cliqueLocallyConnectedDec (bitEncode (diamond 3)) = true := by
  have hw : WellFormed (diamond 3) := ⟨by decide, diamond_locallyConnected 3, by decide, by decide⟩
  have hf : CliqueClawFreeFeasible (diamond 3) := by
    refine ⟨{0, 2, 3}, by decide, fun x hx y hy hxy => ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rw [diamond_adj]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
  simp [cliqueLocallyConnectedDec, bitDecode_bitEncode, hw, hf]

/-- The diamond is locally connected but has no clique of size four, since `0` and `1` are not
adjacent: rejected with `K = 4`. -/
example : cliqueLocallyConnectedDec (bitEncode (diamond 4)) = false := by
  have hw : WellFormed (diamond 4) := ⟨by decide, diamond_locallyConnected 4, by decide, le_rfl⟩
  have hf : ¬ CliqueClawFreeFeasible (diamond 4) := by
    rintro ⟨S, hS, hc⟩
    have h4 : S.card ≤ 4 := by simpa using S.card_le_univ
    dsimp only at hS
    have hu : S = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    subst hu
    have h := hc (Finset.mem_coe.2 (Finset.mem_univ (0 : Fin 4)))
      (Finset.mem_coe.2 (Finset.mem_univ 1)) (by decide)
    rw [diamond_adj] at h
    exact absurd h (by decide)
  simp [cliqueLocallyConnectedDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` has the clique `{0, 1}` of size two, but the neighbours `0` and `2` of
`1` are not adjacent: the local-connectivity clause rejects it. -/
example : CliqueClawFreeFeasible ((3, [(0, 1), (1, 2)], 2) : CliqueClawFreeInstance) ∧
    cliqueLocallyConnectedDec
      (bitEncode ((3, [(0, 1), (1, 2)], 2) : CliqueClawFreeInstance)) = false := by
  set G := Graph ((3, [(0, 1), (1, 2)], 2) : CliqueClawFreeInstance)
  have hadj : ∀ u v : Fin 3, G.Adj u v ↔ (u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u := fun u v => by
    simp only [G, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2)], 2) : CliqueClawFreeInstance) := by
    rintro ⟨-, hc, -⟩
    have hbot : G.induce (G.neighborSet 1) = ⊥ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.bot_adj,
        iff_false]
      rw [SimpleGraph.mem_neighborSet, hadj] at ha hb
      rw [hadj]
      fin_cases a <;> fin_cases b <;> simp_all
    have h := (hc 1).preconnected ⟨0, by rw [SimpleGraph.mem_neighborSet, hadj]; decide⟩
      ⟨2, by rw [SimpleGraph.mem_neighborSet, hadj]; decide⟩
    rw [hbot, SimpleGraph.reachable_bot] at h
    have h' := congrArg Subtype.val h
    simp at h'
  refine ⟨⟨{0, 1}, by decide, ?_⟩, by simp [cliqueLocallyConnectedDec, bitDecode_bitEncode, hw]⟩
  rw [Finset.coe_pair, SimpleGraph.isClique_pair]
  intro
  rw [hadj]; decide

/-- A single vertex is a clique of size one, but its neighbourhood is empty, and Mathlib's
connected graphs are nonempty: the local-connectivity clause rejects it. -/
example : CliqueClawFreeFeasible ((1, [], 1) : CliqueClawFreeInstance) ∧
    ¬ WellFormed ((1, [], 1) : CliqueClawFreeInstance) := by
  refine ⟨⟨{0}, by decide, by simp⟩, ?_⟩
  rintro ⟨-, hc, -⟩
  obtain ⟨⟨x, hx⟩⟩ := (hc 0).nonempty
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hx

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed (diamond 0) ∧ ¬ WellFormed (diamond 5) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cliqueLocallyConnectedDec [true] = false := by
  have h : bitDecode (α := CliqueClawFreeInstance) [true] = none := rfl
  simp [cliqueLocallyConnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueLocallyConnected
