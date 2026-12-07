/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.IncompatibleArcs
import Mathlib.Tactic.FinCases

/-!
# Incompatible arc tests

The diamond DAG on `Fin 4` with arcs `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3` (source `0`, sink
`3`), with the identity order and with the order `0, 2, 1, 3`. Checks: compatible pairs found by
explicit paths and incompatible pairs refuted by a search over all lists of at most four vertices
(including a non-arc pair that is a non-contiguous sublist of a path, and two arcs that lie on
different source-to-sink paths), incompatible arc sets and their failures, the arcs crossing each
gap computed from the definition, the positions of the source and the sink, maximality for every
gap `0 < i < 4` and its failure for the empty gap `i = 0` and for a non-maximal set, the
`s`-`t` path condition and its failure, and arcs on source-to-sink paths. In the directed
`2`-cycle, the two arcs lie on the closed walk `[0, 1, 0]` but on no directed path.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Digraph.IncompatibleArcs

open MathlibExt.Combinatorics.Digraph.SafeSequences (IsSTDAG IsPath)
open _root_.Digraph

/-- Arc relation of the diamond `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`. -/
def diamondArc (a b : Fin 4) : Bool :=
  ([(0, 1), (0, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)).contains (a, b)

/-- The diamond DAG with source `0` and sink `3`. -/
def diamond : Digraph (Fin 4) := ⟨fun a b => diamondArc a b = true⟩

instance : DecidableRel diamond.Adj := fun a b =>
  inferInstanceAs (Decidable (diamondArc a b = true))

/-- The identity order of `Fin 4` as a bijection onto positions. -/
def idOrder : Fin 4 ≃ Fin (Fintype.card (Fin 4)) := finCongr (Fintype.card_fin 4).symm

/-- The order `0, 2, 1, 3`: vertex `2` at position `1` and vertex `1` at position `2`. -/
def swapOrder : Fin 4 ≃ Fin (Fintype.card (Fin 4)) := (Equiv.swap 1 2).trans idOrder

/-- The identity order is a topological order of the diamond. -/
theorem idOrder_isTopologicalOrder : diamond.IsTopologicalOrder idOrder := by
  unfold Digraph.IsTopologicalOrder
  decide

/-- The order `0, 2, 1, 3` is a topological order of the diamond. -/
theorem swapOrder_isTopologicalOrder : diamond.IsTopologicalOrder swapOrder := by
  unfold Digraph.IsTopologicalOrder
  decide

/-- The order `0, 2, 1, 3` is not the identity order. -/
example : swapOrder 1 ≠ idOrder 1 := by decide

/-- The diamond is a `0`-`3` DAG. -/
theorem diamond_isSTDAG : IsSTDAG diamond 0 3 where
  isAcyclic := idOrder_isTopologicalOrder.isAcyclic
  reach_source v := by
    have h01 : diamond.Adj 0 1 := by decide
    have h02 : diamond.Adj 0 2 := by decide
    have h13 : diamond.Adj 1 3 := by decide
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact .single h02
    · exact (Relation.ReflTransGen.single h01).tail h13
  reach_sink v := by
    have h01 : diamond.Adj 0 1 := by decide
    have h13 : diamond.Adj 1 3 := by decide
    have h23 : diamond.Adj 2 3 := by decide
    fin_cases v
    · exact (Relation.ReflTransGen.single h01).tail h13
    · exact .single h13
    · exact .single h23
    · exact .refl

/-- Every directed path of the diamond has at most four vertices, so a property refuted on all
lists `List.ofFn v` with `v : Fin k → Fin 4` and `k ≤ 4` is refuted on every directed path:
unfolding `ArcsCompatible`, no such list is a chain of arcs containing both pairs. -/
theorem not_arcsCompatible_of_forall {e f : Fin 4 × Fin 4}
    (h : ∀ k : Fin 5, ∀ v : Fin k → Fin 4, ¬ ((List.ofFn v).IsChain diamond.Adj ∧
      [e.1, e.2] <:+: List.ofFn v ∧ [f.1, f.2] <:+: List.ofFn v)) :
    ¬ diamond.ArcsCompatible e f := by
  rintro ⟨p, ⟨hch, hnd⟩, he, hf⟩
  have hlen : p.length < 5 := by
    have := hnd.length_le_card
    rw [Fintype.card_fin] at this
    omega
  have hp := h ⟨p.length, hlen⟩ p.get
  rw [List.ofFn_get] at hp
  exact hp ⟨hch, he, hf⟩

/-! ### Compatible and incompatible pairs, from the definition -/

/-- `0 → 1` and `1 → 3` are compatible: both lie on the path `[0, 1, 3]`. -/
example : diamond.ArcsCompatible (0, 1) (1, 3) :=
  ⟨[0, 1, 3], ⟨by decide, by decide⟩, by decide, by decide⟩

/-- An arc is compatible with itself. -/
example : diamond.ArcsCompatible (0, 2) (0, 2) :=
  ⟨[0, 2], ⟨by decide, by decide⟩, by decide, by decide⟩

/-- `0 → 1` and `2 → 3` are incompatible: they lie on different source-to-sink paths. -/
theorem not_arcsCompatible_01_23 : ¬ diamond.ArcsCompatible (0, 1) (2, 3) :=
  not_arcsCompatible_of_forall (by decide +kernel)

/-- `0 → 2` and `1 → 3` are incompatible. -/
theorem not_arcsCompatible_02_13 : ¬ diamond.ArcsCompatible (0, 2) (1, 3) :=
  not_arcsCompatible_of_forall (by decide +kernel)

/-- The pair `(0, 3)` is not an arc, so it is compatible with nothing, although `[0, 3]` is a
non-contiguous sublist of the path `[0, 1, 3]`. -/
theorem not_arcsCompatible_03_03 : ¬ diamond.ArcsCompatible (0, 3) (0, 3) :=
  not_arcsCompatible_of_forall (by decide +kernel)

/-- The reversed pair `(1, 0)` is compatible with nothing. -/
example : ¬ diamond.ArcsCompatible (1, 0) (0, 1) := fun h => by
  have := h.adj
  revert this
  decide

/-- Compatibility is symmetric. -/
example : diamond.ArcsCompatible (1, 3) (0, 1) :=
  ArcsCompatible.symm ⟨[0, 1, 3], ⟨by decide, by decide⟩, by decide, by decide⟩

/-! ### Incompatible arc sets, from the definition -/

/-- `{0 → 1, 2 → 3}` is an incompatible arc set. -/
theorem isIncompatibleArcSet_01_23 :
    diamond.IsIncompatibleArcSet {((0 : Fin 4), (1 : Fin 4)), (2, 3)} := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases he with rfl | rfl <;> decide
  · rw [Set.pairwise_pair]
    exact fun _ => ⟨not_arcsCompatible_01_23, fun h => not_arcsCompatible_01_23 h.symm⟩

/-- `{0 → 1, 1 → 3}` is not an incompatible arc set: the two arcs are compatible. -/
example : ¬ diamond.IsIncompatibleArcSet {((0 : Fin 4), (1 : Fin 4)), (1, 3)} := fun h =>
  h.2 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) (by decide)
    ⟨[0, 1, 3], ⟨by decide, by decide⟩, by decide, by decide⟩

/-- `{(0, 3)}` is not an incompatible arc set: `(0, 3)` is not an arc. -/
example : ¬ diamond.IsIncompatibleArcSet {((0 : Fin 4), (3 : Fin 4))} := fun h => by
  have := h.1 _ rfl
  revert this
  decide

/-! ### Arcs crossing a gap, from the definition -/

/-- The gap `2` of the identity order is crossed by `0 → 2` and `1 → 3`. -/
theorem gapArcs_id_two :
    diamond.gapArcs idOrder 2 = {((0 : Fin 4), (2 : Fin 4)), (1, 3)} := by
  ext ⟨a, b⟩
  change (diamond.Adj a b ∧ (idOrder a : ℕ) < 2 ∧ 2 ≤ (idOrder b : ℕ)) ↔
    (a, b) = (0, 2) ∨ (a, b) = (1, 3)
  revert a b
  decide

/-- The gap `1` of the identity order is crossed by the two arcs leaving the source. -/
theorem gapArcs_id_one :
    diamond.gapArcs idOrder 1 = {((0 : Fin 4), (1 : Fin 4)), (0, 2)} := by
  ext ⟨a, b⟩
  change (diamond.Adj a b ∧ (idOrder a : ℕ) < 1 ∧ 1 ≤ (idOrder b : ℕ)) ↔
    (a, b) = (0, 1) ∨ (a, b) = (0, 2)
  revert a b
  decide

/-- The gap `3` of the identity order is crossed by the two arcs entering the sink. -/
theorem gapArcs_id_three :
    diamond.gapArcs idOrder 3 = {((1 : Fin 4), (3 : Fin 4)), (2, 3)} := by
  ext ⟨a, b⟩
  change (diamond.Adj a b ∧ (idOrder a : ℕ) < 3 ∧ 3 ≤ (idOrder b : ℕ)) ↔
    (a, b) = (1, 3) ∨ (a, b) = (2, 3)
  revert a b
  decide

/-- The gap `2` of the order `0, 2, 1, 3` is crossed by `0 → 1` and `2 → 3`. -/
theorem gapArcs_swap_two :
    diamond.gapArcs swapOrder 2 = {((0 : Fin 4), (1 : Fin 4)), (2, 3)} := by
  ext ⟨a, b⟩
  change (diamond.Adj a b ∧ (swapOrder a : ℕ) < 2 ∧ 2 ≤ (swapOrder b : ℕ)) ↔
    (a, b) = (0, 1) ∨ (a, b) = (2, 3)
  revert a b
  decide

/-- No arc crosses the gap `0`. -/
theorem gapArcs_id_zero : diamond.gapArcs idOrder 0 = ∅ := by
  ext ⟨a, b⟩
  change (diamond.Adj a b ∧ (idOrder a : ℕ) < 0 ∧ 0 ≤ (idOrder b : ℕ)) ↔ False
  revert a b
  decide

/-- `0 → 1` does not cross the gap `2` of the identity order (its head is at position `1`),
`2 → 3` does not cross it (its tail is at position `2`), and `(0, 3)` is not an arc although
its positions straddle the gap. -/
example : ((0 : Fin 4), (1 : Fin 4)) ∉ diamond.gapArcs idOrder 2 ∧
    ((2 : Fin 4), (3 : Fin 4)) ∉ diamond.gapArcs idOrder 2 ∧
    ((0 : Fin 4), (3 : Fin 4)) ∉ diamond.gapArcs idOrder 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂, h₃⟩ <;> revert h₁ h₂ h₃ <;> decide

/-! ### The theorems on the diamond -/

/-- Every topological order of the diamond puts the source `0` first and the sink `3` last. -/
example : (swapOrder 0 : ℕ) = 0 ∧ (swapOrder 3 : ℕ) + 1 = 4 :=
  ⟨swapOrder_isTopologicalOrder.val_source_eq_zero diamond_isSTDAG,
    swapOrder_isTopologicalOrder.val_sink_add_one diamond_isSTDAG⟩

/-- The arcs crossing a gap of the order `0, 2, 1, 3` are pairwise incompatible. -/
example : (diamond.gapArcs swapOrder 2).Pairwise fun e f => ¬ diamond.ArcsCompatible e f :=
  swapOrder_isTopologicalOrder.pairwise_not_arcsCompatible_gapArcs 2

/-- `0 → 2` does not cross the gap `2` of `0, 2, 1, 3` and is compatible with `2 → 3`, which
does. -/
example : ∃ f ∈ diamond.gapArcs swapOrder 2, diamond.ArcsCompatible (0, 2) f :=
  exists_arcsCompatible_mem_gapArcs swapOrder_isTopologicalOrder diamond_isSTDAG
    (by decide) (by decide) (by decide) (by rw [gapArcs_swap_two]; decide)

/-- The arcs crossing each gap `0 < i < 4` form a maximal incompatible arc set. -/
example : ∀ i, 0 < i → i < 4 →
    Maximal diamond.IsIncompatibleArcSet (diamond.gapArcs idOrder i) :=
  fun _ hi₀ hi => maximal_isIncompatibleArcSet_gapArcs idOrder_isTopologicalOrder
    diamond_isSTDAG hi₀ (by simpa using hi)

/-- The set `{0 → 1, 2 → 3}` crossing the gap `2` of `0, 2, 1, 3` is maximal. -/
example : Maximal diamond.IsIncompatibleArcSet {((0 : Fin 4), (1 : Fin 4)), (2, 3)} := by
  rw [← gapArcs_swap_two]
  exact maximal_isIncompatibleArcSet_gapArcs swapOrder_isTopologicalOrder diamond_isSTDAG
    (by decide) (by decide)

/-- The set `{0 → 1}` is an incompatible arc set but not a maximal one: `2 → 3` can be added. -/
example : ¬ Maximal diamond.IsIncompatibleArcSet {((0 : Fin 4), (1 : Fin 4))} := by
  intro h
  have hsub := h.2 isIncompatibleArcSet_01_23 (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have h23 : ((2 : Fin 4), (3 : Fin 4)) ∈ ({((0 : Fin 4), (1 : Fin 4))} : Set (Fin 4 × Fin 4)) :=
    hsub (Set.mem_insert_of_mem _ rfl)
  revert h23
  decide

/-- The empty set of arcs crossing the gap `0` is not maximal, so the hypothesis `0 < i` is
needed. -/
example : ¬ Maximal diamond.IsIncompatibleArcSet (diamond.gapArcs idOrder 0) := by
  rw [gapArcs_id_zero]
  intro h
  have hsub := h.2 isIncompatibleArcSet_01_23 (Set.empty_subset _)
  exact hsub (Set.mem_insert _ _)

/-- The arc `2 → 3` lies on a directed path from `0` to `3`. -/
example : ∃ p ∈ diamond.paths, IsPath diamond 0 3 p ∧ [2, 3] <:+: p :=
  exists_mem_paths_isPath_infix diamond_isSTDAG (by decide)

/-- Every vertex of the diamond lies on one of the paths `[0, 1, 3]`, `[0, 2, 3]`. -/
example : IsSTDAG diamond 0 3 := by
  refine isSTDAG_iff.mpr ⟨idOrder_isTopologicalOrder.isAcyclic, fun v => ?_⟩
  fin_cases v
  · exact ⟨[0, 1, 3], ⟨by decide, rfl, rfl⟩, by decide⟩
  · exact ⟨[0, 1, 3], ⟨by decide, rfl, rfl⟩, by decide⟩
  · exact ⟨[0, 2, 3], ⟨by decide, rfl, rfl⟩, by decide⟩
  · exact ⟨[0, 2, 3], ⟨by decide, rfl, rfl⟩, by decide⟩

/-- The diamond is not a `1`-`3` DAG: the vertex `0` is not reachable from `1`. -/
example : ¬ IsSTDAG diamond 1 3 := by
  intro h
  have := idOrder_isTopologicalOrder.le_of_reflTransGen (h.reach_source 0)
  revert this
  decide

/-- The directed `2`-cycle `0 → 1 → 0`. -/
def twoCycle : Digraph (Fin 2) := ⟨fun a b => a ≠ b⟩

/-- In the `2`-cycle the arcs `0 → 1` and `1 → 0` are incompatible: a directed path repeats no
vertex, so it has at most two vertices, although the walk `[0, 1, 0]` contains both arcs. -/
example : ¬ twoCycle.ArcsCompatible (0, 1) (1, 0) := by
  rintro ⟨p, ⟨-, hnd⟩, he, hf⟩
  have hlen : p.length < 3 := by
    have := hnd.length_le_card
    rw [Fintype.card_fin] at this
    omega
  have key : ∀ k : Fin 3, ∀ v : Fin k → Fin 2,
      ¬ ([0, 1] <:+: List.ofFn v ∧ [1, 0] <:+: List.ofFn v) := by decide +kernel
  have hp := key ⟨p.length, hlen⟩ p.get
  rw [List.ofFn_get] at hp
  exact hp ⟨he, hf⟩

end MathlibExtTest.Combinatorics.Digraph.IncompatibleArcs
