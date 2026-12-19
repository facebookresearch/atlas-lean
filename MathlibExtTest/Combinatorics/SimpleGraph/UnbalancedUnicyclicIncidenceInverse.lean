/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.UnbalancedUnicyclicIncidenceInverse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# An unbalanced even cycle with a pendant edge

The square has one negative edge, with both incidence signs negative; the other three cycle
edges and the pendant edge are positive. Its incidence inverse has negative half-entries
on the first edge, a positive half-entry on the next, and a pendant row supported only on
the leaf. Making every cycle edge positive instead gives a singular incidence matrix.
-/

open Matrix Finset
namespace SimpleGraph.UnicyclicIncidence.Examples

private abbrev F := Fin 5
private abbrev es : Finset (Sym2 F) := {s(0, 1), s(1, 2), s(2, 3), s(0, 3), s(0, 4)}
private abbrev G : SimpleGraph F := fromEdgeSet (↑es : Set (Sym2 F))
private abbrev E := G.edgeSet
local instance : Fintype E := G.fintypeEdgeSet
private abbrev e01 : E := ⟨s(0, 1), by decide⟩
private abbrev e12 : E := ⟨s(1, 2), by decide⟩
private abbrev e04 : E := ⟨s(0, 4), by decide⟩
private def C : G.Walk 0 0 := Walk.cons (v := 1) (by decide) <| .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <| .cons (by decide) .nil
private lemma hc : C.IsCycle := by
  rw [C, Walk.cons_isCycle_iff, Walk.isPath_def]; decide
private lemma hg : G.Connected := by decide +kernel
private lemma cardE : Nat.card E = Nat.card F := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide +kernel

private lemma common {i j : F} {p : G.Walk i i} {q : G.Walk j j} (hp : p.IsCycle)
    (hq : q.IsCycle) {e : Sym2 F} (he : e ∈ p.edges) : e ∈ q.edges := by
  classical
  by_contra hmiss
  have hn : ¬G.IsBridge e := fun hb ↦ hb.notMem_edges_of_isCycle hp he
  have conn := hg.preconnected.connected_deleteEdges_of_not_isBridge hn
  have ht : (G.deleteEdges {e}).IsTree := by
    apply isTree_iff_connected_and_card.mpr
    refine ⟨conn, ?_⟩
    change (G.deleteEdges {e}).edgeSet.ncard + 1 = _
    rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one (p.edges_subset_edgeSet he)]
    exact cardE
  exact ht.isAcyclic (q.toDeleteEdge e hmiss) (hq.transfer _)

private def valN (i : F) (e : E) : ℤ :=
  if i ∉ e.val then 0 else if e = e01 then -1 else if i = 0 ∨ (e = e12 ∧ i = 1) ∨
    (e.val = s(2, 3) ∧ i = 2) then 1 else -1
private def N : Matrix F E ℝ := fun i e ↦ (valN i e : ℝ)
private def sg (e : Sym2 F) : ℤ := if e = e01.val then -1 else 1
private def σ (e : Sym2 F) : ℝ := sg e
private lemma off (i : F) (e : E) (hi : i ∉ e.val) : N i e = 0 := by simp [N, valN, hi]
private lemma ends (a b : F) (h : G.Adj a b) : let e : E := ⟨s(a, b), h⟩
    N a e ^ 2 = 1 ∧ N b e ^ 2 = 1 ∧ N a e * N b e = -σ s(a, b) := by
  have m : ∀ (a b : F) (h : G.Adj a b), let e : E := ⟨s(a, b), h⟩
      valN a e ^ 2 = 1 ∧ valN b e ^ 2 = 1 ∧ valN a e * valN b e = -sg s(a, b) := by decide +kernel
  dsimp only [N, σ]; obtain ⟨ha, hb, hp⟩ := m a b h
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hp⟩

private lemma neg : (C.edges.map σ).prod = -1 := by norm_num [C, σ, sg, Sym2.eq_iff]
private abbrev toLeaf : G.Walk 0 4 := .cons (by decide) .nil

private theorem square_leaf : ∃ X : Matrix E F ℝ, X * N = 1 ∧ N * X = 1 ∧
    X e01 4 = -1 / 2 ∧ X e12 1 = 1 / 2 ∧ X e04 0 = 0 ∧ X e04 4 = -1 := by
  have uniq (v : F) (w : G.Walk v v) (hw : w.IsCycle) : w.edges.toFinset = C.edges.toFinset := by
    ext e; simp only [List.mem_toFinset]; exact ⟨common hw hc, common hc hw⟩
  obtain ⟨_, X, hl, hr, rows⟩ := inverse_entries G hg C hc uniq σ neg N off ends
  refine ⟨X, hl, hr, ?_, ?_, ?_, ?_⟩
  · have he := (rows 0 1 (by decide)).2 4 toLeaf (by decide)
    norm_num [C, σ, sg, N, valN, toLeaf, Sym2.eq_iff] at he ⊢; exact he
  · have he := (rows 1 2 (by decide)).2 1 .nil (by simp)
    norm_num [C, σ, sg, N, valN, Sym2.eq_iff] at he ⊢; exact he
  · have he := (rows 0 4 (by decide)).2 0 .nil (by simp)
    simpa [C, Sym2.eq_iff] using he
  · have he := (rows 4 0 (by decide)).2 4 .nil (by simp)
    have hsep : ¬(G.deleteEdges {s((4 : F), 0)}).Reachable 0 4 := by decide +kernel
    simp only [ite_eq_right hsep] at he
    have ee : (⟨s((4 : F), 0), by decide⟩ : E) = e04 := Subtype.ext Sym2.eq_swap
    simpa [C, N, valN, Sym2.eq_iff, ee] using he

private def balancedEntry (i : F) (e : E) : ℤ :=
  if i = 0 ∧ e = e01 then 1 else valN i e
private def balanced : Matrix F E ℝ := fun i e ↦ (balancedEntry i e : ℝ)

-- Only one endpoint sign is changed. All edges are now positive, so the cycle is balanced.
private theorem no_balanced_inverse : ¬∃ Y : Matrix E F ℝ, balanced * Y = 1 := by
  rintro ⟨Y, hY⟩
  have hsum : ∀ e : E, ∑ i : F, balancedEntry i e = 0 := by decide +kernel
  have hz : (1 : F → ℝ) ᵥ* balanced = 0 := by
    ext e
    simp only [vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply, balanced]
    exact_mod_cast hsum e
  have he := congrArg (fun z : E → ℝ ↦ z ᵥ* Y) hz
  rw [vecMul_vecMul, hY, vecMul_one, zero_vecMul] at he
  exact one_ne_zero (congrFun he 0 : (1 : ℝ) = 0)

end SimpleGraph.UnicyclicIncidence.Examples
