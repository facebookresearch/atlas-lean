/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreeIsomorphicEdgeBisectionDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TreeIsomorphicEdgeBisection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : TreeIsomorphicEdgeBisectionInstance) :
    treeIsomorphicEdgeBisectionDec (bitEncode i) = true ↔ WellFormed i ∧ TreeIsomorphicEdgeBisectionFeasible i := by
  simp [treeIsomorphicEdgeBisectionDec, bitDecode_bitEncode]

/-- A single vertex splits into two empty, isomorphic halves. -/
example :
    treeIsomorphicEdgeBisectionDec
        (bitEncode ((1, []) : TreeIsomorphicEdgeBisectionInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, .of_subsingleton⟩, ⊥, ⊥, disjoint_bot_left, ?_,
    ⟨SimpleGraph.Iso.refl⟩⟩
  ext u v
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A single edge cannot be split into two isomorphic halves: one half gets the edge and the
other none. -/
example :
    WellFormed ((2, [(0, 1)]) : TreeIsomorphicEdgeBisectionInstance) ∧
      treeIsomorphicEdgeBisectionDec
        (bitEncode ((2, [(0, 1)]) : TreeIsomorphicEdgeBisectionInstance)) = false := by
  have hG : ∀ u v : Fin 2,
      (Graph ((2, [(0, 1)]) : TreeIsomorphicEdgeBisectionInstance)).Adj u v ↔ u ≠ v := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hT : (Graph ((2, [(0, 1)]) : TreeIsomorphicEdgeBisectionInstance)).IsTree := by
    have hE : (Graph ((2, [(0, 1)]) : TreeIsomorphicEdgeBisectionInstance)).edgeSet =
        {s(0, 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v => fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨⟨fun u v => ?_⟩, ?_⟩
    · rcases eq_or_ne u v with rfl | h
      · rfl
      · exact SimpleGraph.Adj.reachable ((hG u v).2 h)
    · rw [Nat.card_coe_set_eq, hE, Set.ncard_singleton, Nat.card_eq_fintype_card,
        Fintype.card_fin]
  have hf : ¬ TreeIsomorphicEdgeBisectionFeasible
      ((2, [(0, 1)]) : TreeIsomorphicEdgeBisectionInstance) := by
    rintro ⟨T₁, T₂, hd, hs, ⟨f⟩⟩
    have h01 : (T₁ ⊔ T₂).Adj 0 1 := hs ▸ (hG 0 1).2 (by decide)
    have hboth : ¬ (T₁.Adj 0 1 ∧ T₂.Adj 0 1) := fun ⟨h₁, h₂⟩ =>
      absurd (hd.le_bot ⟨h₁, h₂⟩) (by simp)
    have key : ∀ (A B : SimpleGraph (Fin 2)), A.Adj 0 1 → ¬ B.Adj 0 1 → (A ≃g B) → False := by
      intro A B hA hB e
      have hsym : ∀ a b : Fin 2, B.Adj a b → B.Adj 0 1 := by
        intro a b h
        have := h.ne
        fin_cases a <;> fin_cases b <;> simp_all [B.adj_comm]
      exact hB (hsym _ _ (e.map_adj_iff.2 hA))
    rcases h01 with h | h
    · exact key T₁ T₂ h (fun h' => hboth ⟨h, h'⟩) f
    · exact key T₂ T₁ h (fun h' => hboth ⟨h', h⟩) f.symm
  exact ⟨⟨by decide, hT⟩, by simp [treeIsomorphicEdgeBisectionDec, bitDecode_bitEncode, hf]⟩

/-- A graph that is not a tree is malformed, although its two empty halves are isomorphic. -/
example :
    TreeIsomorphicEdgeBisectionFeasible ((2, []) : TreeIsomorphicEdgeBisectionInstance) ∧
      treeIsomorphicEdgeBisectionDec
        (bitEncode ((2, []) : TreeIsomorphicEdgeBisectionInstance)) = false := by
  have hbot : Graph ((2, []) : TreeIsomorphicEdgeBisectionInstance) = ⊥ := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : ¬ WellFormed ((2, []) : TreeIsomorphicEdgeBisectionInstance) := by
    rintro ⟨-, h⟩
    have := h.connected.preconnected 0 1
    rw [hbot, SimpleGraph.reachable_bot] at this
    exact absurd this (by decide)
  exact ⟨⟨⊥, ⊥, disjoint_bot_left, by rw [hbot, bot_sup_eq], ⟨SimpleGraph.Iso.refl⟩⟩,
    by simp [treeIsomorphicEdgeBisectionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : treeIsomorphicEdgeBisectionDec [true] = false := by
  have h : bitDecode (α := TreeIsomorphicEdgeBisectionInstance) [true] = none := rfl
  simp [treeIsomorphicEdgeBisectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreeIsomorphicEdgeBisection
