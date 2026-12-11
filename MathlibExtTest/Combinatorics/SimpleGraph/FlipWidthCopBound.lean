/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FlipWidthCopBound
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.NormNum

open Finset SimpleGraph

-- Isolating vertex 1 in the path 0-1-2-3 costs at most three parts. The vertex remains,
-- both adjacent edges disappear, and the edge not incident to it is untouched.
example : let G := pathGraph 4
    let S : Set (Fin 4) := {1}
    let H := ((⊤ : G.Subgraph).induce Sᶜ).spanningCoe
    G.IsKFlip H 3 ∧ ¬H.Adj 0 1 ∧ ¬H.Adj 1 2 ∧ H.Adj 2 3 := by
  refine ⟨(pathGraph 4).isKFlip_isolate {1} (k := 1) (by simp), ?_⟩
  norm_num [pathGraph_adj, Subgraph.spanningCoe_adj, Subgraph.induce_adj]

private abbrev singleEdge := (⊤ : SimpleGraph Bool)

-- Against at most one cop at radius one, the robber can always stay or cross the edge to
-- the unoccupied endpoint. The old and new occupied sets must not be confused.
private lemma evades {k : ℕ} {old : Finset Bool} {v : Bool} (h : singleEdge.CopWinning 1 k old v)
    (hk : k ≤ 1) (hv : v ∉ old) : False := by
  induction h with
  | @move old v dest budget _ ih =>
    obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card
      (show dest.card < (univ : Finset Bool).card by simp; omega)
    apply ih w _ hw hw
    by_cases he : v = w
    · subst w
      refine ⟨.nil, by simp, by simp, ?_⟩
      simpa using Or.inl hv
    · let p : singleEdge.Walk v w := .cons he .nil
      refine ⟨p, by simp [p, he], by simp [p], ?_⟩
      simpa [p] using And.intro (Or.inl hv) (Or.inr hw)

-- One part complements the whole edge to an edgeless graph, trapping the runner at once.
-- Two helicopter cops, not one, are necessary at radius one.
example : singleEdge.flipWidth 1 = 1 ∧ singleEdge.copWidth 1 = 2 := by
  have hf : singleEdge.IsKFlip ⊥ 1 := by
    refine ⟨fun _ => 0, fun _ _ => True, ⟨fun _ _ _ => trivial⟩, ?_⟩
    simp [singleEdge]
  have fw := singleEdge.flipWidth_isLeast 1
  have cw := singleEdge.copWidth_isLeast 1
  constructor
  · refine le_antisymm (fw.2 ⟨le_rfl, fun _ => .move ⊥ hf ?_⟩) fw.1.1
    rintro _ _ ⟨_, h⟩; exact h.elim
  · refine le_antisymm (cw.2 (fun _ => .move univ (by simp) ?_)) ?_
    · intro w _ hw; exact (hw (mem_univ w)).elim
    · by_contra! hn
      exact evades (cw.1 false) (by omega) (notMem_empty _)

-- At radius zero, putting one cop at the initial vertex leaves no legal escape, so the
-- strategy simulation works with a flip budget of three in every finite graph.
example {V : Type*} [Finite V] (G : SimpleGraph V) : G.flipWidth 0 ≤ 3 := by
  apply (G.flipWidth_le_copWidth_add_pow 0).1 1
  intro v
  refine .move {v} (by simp) ?_
  intro w ⟨p, _, hp, _⟩ hw
  have hlen : p.length = 0 := by simpa using hp
  exact (hw (Finset.mem_singleton.mpr (Walk.eq_of_length_eq_zero hlen).symm)).elim

-- Zero vertices do not erase the positive-width convention for flips.
example (r : ℕ∞) : (⊥ : SimpleGraph (Fin 0)).copWidth r = 0 ∧
    (⊥ : SimpleGraph (Fin 0)).flipWidth r = 1 := by
  let G := (⊥ : SimpleGraph (Fin 0))
  exact ⟨Nat.eq_zero_of_le_zero ((G.copWidth_isLeast r).2 (fun v => Fin.elim0 v)),
    le_antisymm ((G.flipWidth_isLeast r).2 ⟨le_rfl, fun v => Fin.elim0 v⟩)
      (G.flipWidth_isLeast r).1.1⟩
