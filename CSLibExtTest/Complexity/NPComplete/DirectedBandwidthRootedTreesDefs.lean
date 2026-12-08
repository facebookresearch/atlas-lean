/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedBandwidthRootedTreesDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees

open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth
  (DirectedBandwidthInstance DirectedBandwidthFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedBandwidthInstance) :
    directedBandwidthRootedTreesDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedBandwidthFeasible i := by
  simp [directedBandwidthRootedTreesDec, bitDecode_bitEncode]

/-- If some rank increases along every arc, the arcs have no directed cycle. -/
private theorem acyclic_of_rank (A : List (ℕ × ℕ)) (r : ℕ → ℕ) (hA : ∀ a ∈ A, r a.1 < r a.2) :
    ∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ A) v v := by
  intro v h
  have key : ∀ {x y}, Relation.TransGen (fun u w => (u, w) ∈ A) x y → r x < r y := by
    intro x y hxy
    induction hxy with
    | single hab => exact hA _ hab
    | tail _ hbc ih => exact ih.trans (hA _ hbc)
  exact lt_irrefl _ (key h)

/-- The arcs `0 → 1` and `0 → 2`. -/
private abbrev starArcs : List (ℕ × ℕ) := [(0, 1), (0, 2)]

/-- The out-star `0 → 1`, `0 → 2` with bound `K`. -/
private abbrev outStar (K : ℕ) : DirectedBandwidthInstance := (3, starArcs, K)

/-- The out-star's arcs are distinct, in range and loop-free. -/
private theorem starSimple : starArcs.Nodup ∧ ∀ a ∈ starArcs, a.1 < 3 ∧ a.2 < 3 ∧ a.1 ≠ a.2 := by
  decide

/-- The out-star's underlying graph is a tree: connected with two edges on three vertices. -/
private theorem outStar_isTree : (Graph (outStar 0)).toSimpleGraphInclusive.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have adj : ∀ u v : Fin 3, (Graph (outStar 0)).toSimpleGraphInclusive.Adj u v ↔
      u ≠ v ∧ ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)) := by
    intro u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Graph]
    revert u v
    decide
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · have r : ∀ w : Fin 3, (Graph (outStar 0)).toSimpleGraphInclusive.Reachable 0 w := by
      intro w
      by_cases hw : w = 0
      · rw [hw]
      · exact SimpleGraph.Adj.reachable ((adj 0 w).mpr ⟨Ne.symm hw, Or.inl ⟨rfl, hw⟩⟩)
    exact (r u).symm.trans (r v)
  · have he : (Graph (outStar 0)).toSimpleGraphInclusive.edgeSet = {s(0, 1), s(0, 2)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, adj, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_iff]
        revert a b
        decide
    rw [he, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
    simp

/-- The out-star is a well-formed rooted tree instance for every admissible bound. -/
private theorem outStar_wellFormed (K : ℕ) (h0 : 0 < K) (h3 : K ≤ 3) :
    WellFormed (outStar K) := by
  refine ⟨⟨starSimple, acyclic_of_rank starArcs id (by decide), h0, h3⟩, outStar_isTree,
    fun v => ?_⟩
  constructor
  · refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha hb
    omega
  · refine (Finset.card_le_card fun w hw => ?_).trans (Finset.card_le_two (a := 1) (b := 2))
    simp only [Finset.mem_filter, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- With bound `2` the order `0, 1, 2` works. -/
private theorem outStar2_feasible : DirectedBandwidthFeasible (outStar 2) :=
  ⟨[0, 1, 2], by decide, by decide⟩

/-- The decision problem accepts the out-star with bound `2`. -/
example : directedBandwidthRootedTreesDec (bitEncode (outStar 2)) = true := by
  simp [directedBandwidthRootedTreesDec, bitDecode_bitEncode,
    outStar_wellFormed 2 (by decide) (by decide), outStar2_feasible]

/-- With bound `1` both children would sit right after the root, at the same position. -/
private theorem outStar1_infeasible : ¬ DirectedBandwidthFeasible (outStar 1) := by
  rintro ⟨perm, hp, h⟩
  have h1 := h (0, 1) (by simp)
  have h2 := h (0, 2) (by simp)
  simp only at h1 h2
  change _ ∧ _ ≤ 1 at h1 h2
  have m1 : (1 : ℕ) ∈ perm := hp.mem_iff.mpr (by simp)
  have e : perm.idxOf 1 = perm.idxOf 2 := by omega
  exact absurd ((List.idxOf_inj m1).mp e) (by decide)

/-- The decision problem rejects the well-formed out-star with bound `1`. -/
example : WellFormed (outStar 1) ∧
    directedBandwidthRootedTreesDec (bitEncode (outStar 1)) = false :=
  ⟨outStar_wellFormed 1 (by decide) (by decide),
    by simp [directedBandwidthRootedTreesDec, bitDecode_bitEncode, outStar1_infeasible]⟩

/-- Out-degree `3` is allowed by the parent but not by the restriction to binary trees. -/
example : DirectedBandwidth.WellFormed ((4, [(0, 1), (0, 2), (0, 3)], 3) :
      DirectedBandwidthInstance) ∧
    DirectedBandwidthFeasible ((4, [(0, 1), (0, 2), (0, 3)], 3) : DirectedBandwidthInstance) ∧
    ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3)], 3) : DirectedBandwidthInstance) :=
  ⟨⟨by decide, acyclic_of_rank _ id (by decide), by decide, by decide⟩,
    ⟨[0, 1, 2, 3], by decide, by decide⟩, fun h => absurd (h.2.2 0).2 (by decide)⟩

/-- In-degree `2` is allowed by the parent but not in a rooted tree. -/
example : DirectedBandwidth.WellFormed ((3, [(1, 0), (2, 0)], 2) : DirectedBandwidthInstance) ∧
    DirectedBandwidthFeasible ((3, [(1, 0), (2, 0)], 2) : DirectedBandwidthInstance) ∧
    ¬ WellFormed ((3, [(1, 0), (2, 0)], 2) : DirectedBandwidthInstance) :=
  ⟨⟨by decide, acyclic_of_rank _ (fun v => 3 - v) (by decide), by decide, by decide⟩,
    ⟨[1, 2, 0], by decide, by decide⟩, fun h => absurd (h.2.2 0).1 (by decide)⟩

/-- A disconnected forest is allowed by the parent but is not a tree. -/
example : DirectedBandwidthFeasible ((3, [(0, 1)], 1) : DirectedBandwidthInstance) ∧
    ¬ WellFormed ((3, [(0, 1)], 1) : DirectedBandwidthInstance) := by
  refine ⟨⟨[0, 1, 2], by decide, by decide⟩, fun h => ?_⟩
  obtain ⟨p⟩ := h.2.1.connected.preconnected (2 : Fin 3) 0
  have stay : ∀ {a b : Fin 3} (q : (Graph ((3, [(0, 1)], 1) :
      DirectedBandwidthInstance)).toSimpleGraphInclusive.Walk a b), a = 2 → b = 2 := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hq _ ih =>
      rintro rfl
      simp [Digraph.toSimpleGraphInclusive, Graph] at hq
  exact absurd (stay p rfl) (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedBandwidthRootedTreesDec [true] = false := by
  have h : bitDecode (α := DirectedBandwidthInstance) [true] = none := rfl
  simp [directedBandwidthRootedTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees
