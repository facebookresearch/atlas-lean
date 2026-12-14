/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
  (PartitionIntoPerfectMatchingsInstance Graph PartitionIntoPerfectMatchingsFeasible)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoPerfectMatchingsInstance) :
    partitionIntoPerfectMatchingsPlanarCubicDec (bitEncode i) = true ↔ WellFormed i ∧
        PartitionIntoPerfectMatchingsFeasible i := by
  simp [partitionIntoPerfectMatchingsPlanarCubicDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoPerfectMatchingsInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The degree of a vertex counts the other vertices listed with it in either orientation. -/
private theorem degree_eq (i : PartitionIntoPerfectMatchingsInstance) (v : Fin i.1) [Fintype
    ((Graph i).neighborSet v)] :
    (Graph i).degree v = (Finset.univ.filter fun w : Fin i.1 =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ i.2.1 ∨ ((w : ℕ), (v : ℕ)) ∈ i.2.1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [graph_adj]

/-- A block in which every vertex has the listed partner as its only neighbour inside the block
induces a perfect matching. -/
private theorem isMatching_of_partner {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin k)
    (j : Fin k) (p : Fin n → Fin n) (h₁ : ∀ v, c v = j → c (p v) = j ∧ G.Adj v (p v))
    (h₂ : ∀ v y, c v = j → c y = j → G.Adj v y → y = p v) :
    ((⊤ : G.Subgraph).induce {v | c v = j}).IsMatching := by
  intro v hv
  simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hv
  refine ⟨p v, ?_, fun y hy => ?_⟩
  · simp only [SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq, SimpleGraph.Subgraph.top_adj]
    exact ⟨hv, (h₁ v hv).1, (h₁ v hv).2⟩
  · simp only [SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq,
      SimpleGraph.Subgraph.top_adj] at hy
    exact h₂ v y hv hy.2.1 hy.2.2

/-- In a block inducing a perfect matching, every vertex has a neighbour inside the block. -/
private theorem exists_partner {n k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin k} {j : Fin k}
    (h : ((⊤ : G.Subgraph).induce {v | c v = j}).IsMatching) (v : Fin n) (hv : c v = j) :
    ∃ w, c w = j ∧ G.Adj v w ∧ ∀ y, c y = j → G.Adj v y → y = w := by
  obtain ⟨w, hw, huniq⟩ := h (show v ∈ {v | c v = j} from hv)
  simp only [SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq,
    SimpleGraph.Subgraph.top_adj] at hw huniq
  exact ⟨w, hw.2.1, hw.2.2, fun y hy h' => huniq y ⟨hv, hy, h'⟩⟩

/-- A closed segment does not depend on the order of its endpoints. -/
private theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  ext p
  constructor <;> rintro ⟨t, h0, h1, hx, hy⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

/-- An edge-list graph is planar when an injective drawing `f` of its vertices makes the segments
of any two entries of the list meet only in common endpoints. -/
private theorem edgeGraph_isPlanar {n : ℕ} (es : List (ℕ × ℕ)) (f : ℕ → ℝ × ℝ)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b)
    (hes : es.Pairwise fun e e' =>
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2}) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  have key : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' →
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2} := by
    let : Std.Symm fun e e' : ℕ × ℕ =>
        Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
          {f e.1, f e.2} ∩ {f e'.1, f e'.2} :=
      ⟨fun e e' h => by rwa [Set.inter_comm, Set.inter_comm {f e'.1, f e'.2}]⟩
    exact hes.forall
  right
  refine ⟨fun v => f v, fun a b h => Fin.ext (hinj _ a.2 _ b.2 h),
    fun v w h e => h.ne (Fin.ext (hinj _ v.2 _ w.2 e)), ?_⟩
  intro v w x y h₁ h₂ hne
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
  have hne' : ∀ {a b c d : Fin n}, ({a, b} : Set (Fin n)) ≠ {c, d} →
      ((a : ℕ), (b : ℕ)) ≠ ((c : ℕ), (d : ℕ)) := fun h e => by
    simp only [Prod.mk.injEq] at e
    exact h (by rw [Fin.ext e.1, Fin.ext e.2])
  have h₂' : ({v, w} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm y]
  have h₃' : ({w, v} : Set (Fin n)) ≠ {x, y} := by rwa [Set.pair_comm w]
  have h₄' : ({w, v} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm w, Set.pair_comm y]
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂
  · exact key _ h₁ _ h₂ (hne' hne)
  · simpa only [segment_comm (f y), Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₂')
  · simpa only [segment_comm (f w), Set.pair_comm (f w)] using key _ h₁ _ h₂ (hne' h₃')
  · simpa only [segment_comm (f w), Set.pair_comm (f w), segment_comm (f y),
      Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₄')

/-- The complete graph on four vertices with bound `K`. -/
private abbrev k4 (K : ℕ) : PartitionIntoPerfectMatchingsInstance := (4, [(0, 1), (0, 2), (0, 3),
    (1, 2), (1, 3), (2, 3)], K)

/-- `K_4` drawn as a triangle with a vertex inside. -/
private theorem k4_isPlanar (K : ℕ) : (Graph (k4 K)).IsPlanar := by
  have key : ∀ a < 4, ∀ b < 4, ([2, 10, 6, 5] : List ℕ).getD a 0 = ([2, 10, 6,
      5] : List ℕ).getD b 0 →
      a = b := by decide
  refine edgeGraph_isPlanar _ (fun k => ((([2, 10, 6, 5] : List ℕ).getD k 0 : ℝ),
    (([2, 2, 10, 5] : List ℕ).getD k 0 : ℝ))) (fun a ha b hb h => key a ha b hb (by
      have := congrArg Prod.fst h
      simp only at this
      exact_mod_cast this)) ?_
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (2, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (2, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (10, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (10, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (2, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (6, 10) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (6, 10) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    exfalso; linarith
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (10, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (6, 10) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (5, 5) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]

open Classical in
/-- `K_4` is 3-regular. -/
private theorem k4_regular_zero : (Graph (k4 0)).IsRegularOfDegree 3 := by
  intro v
  rw [degree_eq]
  revert v
  decide

open Classical in
/-- The graph of `K_4` does not depend on the bound. -/
private theorem k4_regular (K : ℕ) : (Graph (k4 K)).IsRegularOfDegree 3 := k4_regular_zero

/-- The blocks `{0, 1}` and `{2, 3}` of `K_4` each induce one edge. -/
private theorem k4_feasible : PartitionIntoPerfectMatchingsFeasible (k4 3) := by
  let : DecidableRel (Graph (k4 3)).Adj := fun u v => decidable_of_iff _ (graph_adj (k4 3) u v).symm
  refine ⟨2, by decide, ![0, 0, 1, 1], fun j => isMatching_of_partner _ _ j ![1, 0, 3, 2]
    (by revert j; decide) (by revert j; decide)⟩

/-- `K_4` is planar and cubic, and splits into two perfect matchings: the decision problem
accepts `K = 3`. -/
example : partitionIntoPerfectMatchingsPlanarCubicDec (bitEncode (k4 3)) = true := by
  have hw : WellFormed (k4 3) :=
    ⟨by unfold PartitionIntoPerfectMatchings.WellFormed; decide, k4_isPlanar 3, k4_regular 3⟩
  simp [partitionIntoPerfectMatchingsPlanarCubicDec, bitDecode_bitEncode, hw, k4_feasible]

/-- With `K = 1`, `K_4` is one block in which every vertex has three neighbours: the decision
problem rejects. -/
example : WellFormed (k4 1) ∧
    partitionIntoPerfectMatchingsPlanarCubicDec (bitEncode (k4 1)) = false := by
  have hf : ¬ PartitionIntoPerfectMatchingsFeasible (k4 1) := by
    rintro ⟨k, hk, c, h⟩
    interval_cases k
    · exact (c 0).elim0
    · obtain ⟨w, -, -, huniq⟩ := exists_partner (h 0) 0 (Subsingleton.elim _ _)
      have h1 := huniq 1 (Subsingleton.elim _ _) ((graph_adj _ _ _).2 (by decide))
      have h2 := huniq 2 (Subsingleton.elim _ _) ((graph_adj _ _ _).2 (by decide))
      exact absurd (h1.trans h2.symm) (by decide)
  exact ⟨⟨by unfold PartitionIntoPerfectMatchings.WellFormed; decide, k4_isPlanar 1,
    k4_regular 1⟩, by simp [partitionIntoPerfectMatchingsPlanarCubicDec, bitDecode_bitEncode, hf]⟩

/-- The single edge is planar and one perfect matching, but its vertices have degree `1`, not `3`:
the decision problem rejects it. -/
example : PartitionIntoPerfectMatchingsFeasible ((2, [(0, 1)],
    1) : PartitionIntoPerfectMatchingsInstance) ∧
    partitionIntoPerfectMatchingsPlanarCubicDec (bitEncode ((2, [(0, 1)],
        1) : PartitionIntoPerfectMatchingsInstance)) = false := by
  let : DecidableRel (Graph ((2, [(0, 1)], 1) : PartitionIntoPerfectMatchingsInstance)).Adj :=
      fun u v => decidable_of_iff _ (graph_adj ((2, [(0, 1)],
          1) : PartitionIntoPerfectMatchingsInstance) u v).symm
  have hw : ¬ WellFormed ((2, [(0, 1)], 1) : PartitionIntoPerfectMatchingsInstance) := by
    classical
    rintro ⟨-, -, h⟩
    have := h 0
    rw [degree_eq] at this
    revert this
    decide
  refine ⟨⟨1, le_rfl, fun _ => 0, fun j => Subsingleton.elim 0 j ▸
    isMatching_of_partner _ _ 0 (fun v => 1 - v) (by decide) (by decide)⟩,
    by simp [partitionIntoPerfectMatchingsPlanarCubicDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoPerfectMatchingsPlanarCubicDec [true] = false := by
  have h : bitDecode (α := PartitionIntoPerfectMatchingsInstance) [true] = none := rfl
  simp [partitionIntoPerfectMatchingsPlanarCubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
