/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.HeapGraph
public import Mathlib.Data.Finset.Card

/-!
# Reference counting on finite heap graphs

The collector starts with every allocated cell live; a live cell is one not yet reclaimed.
It may reclaim a live cell only at count zero. Counts use the fixed directed graph and root set,
not individual pointer slots or repeated external references. Reclaiming one cell can make
another eligible. Both retention invariants hold for every finite legal schedule, without
modeling pointer mutation.
-/

public section

namespace Cslib.GarbageCollection

open Cslib.IMP
open Relation

variable {Addr : Type*} (H : HeapGraph Addr)

local notation "Cell" => ↥H.cells

variable [DecidableEq Addr] [DecidableRel H.graph.Adj] [DecidablePred (· ∈ H.roots)]

/-- In a finite heap, count one for each distinct live predecessor of the allocated target `v`,
plus one if `v` belongs to the root set. The live cells are those not yet reclaimed; `v` itself
need not be live. Multiple pointer slots and repeated external references are not counted. -/
def referenceCount (live : Finset Cell) (v : Cell) : ℕ :=
  (if v ∈ H.roots then 1 else 0) + (live.filter fun u => H.graph.Adj u v).card

/-- Suppose `u` is live (not yet reclaimed). Removing it subtracts one from the count of an
allocated target `v` exactly when `u` points to `v`, even if `v` is no longer live. For any
other target the count is unchanged. This count identity does not assert that removing `u`
is legal. -/
theorem referenceCount_erase_add (live : Finset Cell) {u : Cell} (hu : u ∈ live) (v : Cell) :
    referenceCount H (live.erase u) v + (if H.graph.Adj u v then 1 else 0) =
      referenceCount H live v := by
  have hfilter : (live.erase u).filter (fun w => H.graph.Adj w v) =
      (live.filter fun w => H.graph.Adj w v).erase u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
  simp only [referenceCount, hfilter, Nat.add_assoc]
  by_cases h : H.graph.Adj u v
  · have hm : u ∈ live.filter (fun w => H.graph.Adj w v) := Finset.mem_filter.mpr ⟨hu, h⟩
    simp only [if_pos h, Finset.card_erase_add_one hm]
  · have hn : u ∉ live.filter (fun w => H.graph.Adj w v) :=
      fun hm => h (Finset.mem_filter.mp hm).2
    simp only [if_neg h, Nat.add_zero, Finset.erase_eq_of_notMem hn]

/-- A legal reference-count reclamation step removes a cell that is still live and has count
zero in the current state, leaving all other live cells in place. Removing another cell can
change which cells are eligible. -/
def ReferenceCountStep (live next : Finset Cell) : Prop :=
  ∃ v ∈ live, referenceCount H live v = 0 ∧ next = live.erase v

private theorem count_pos {live : Finset Cell} {v : Cell}
    (h : v ∈ H.roots ∨ ∃ u ∈ live, H.graph.Adj u v) : 0 < referenceCount H live v := by
  rcases h with hr | ⟨u, hu, huv⟩
  · rw [referenceCount, if_pos hr]
    omega
  · have hm : u ∈ live.filter (fun w => H.graph.Adj w v) := Finset.mem_filter.mpr ⟨hu, huv⟩
    have hp := Finset.card_pos.mpr ⟨u, hm⟩
    unfold referenceCount
    omega

-- A family supported by roots or by its own predecessors remains live under every choice.
private theorem supported_survives {S : Set Cell}
    (supported : ∀ v ∈ S, v ∈ H.roots ∨ ∃ u ∈ S, H.graph.Adj u v)
    {live : Finset Cell} (run : ReflTransGen (ReferenceCountStep H) Finset.univ live) :
    ∀ v ∈ S, v ∈ live := by
  induction run with
  | refl => exact fun v _ => Finset.mem_univ v
  | tail _ step ih =>
    intro v hv
    obtain ⟨w, _, hzero, rfl⟩ := step
    refine Finset.mem_erase.mpr ⟨?_, ih v hv⟩
    intro e
    subst w
    have hpos := count_pos H ((supported v hv).imp id
      (fun ⟨u, hu, huv⟩ => ⟨u, ih u hu, huv⟩))
    exact (Nat.ne_of_gt hpos) hzero

private theorem last_pointer {a b : Cell} (h : TransGen H.graph.Adj a b) :
    ∃ u, (u = a ∨ TransGen H.graph.Adj a u) ∧ H.graph.Adj u b := by
  cases h with
  | single hab => exact ⟨a, Or.inl rfl, hab⟩
  | tail hau hub => exact ⟨_, Or.inr hau, hub⟩

/-- **Reference-counting safety and retention of cyclic garbage.** Start with all allocated cells
live in a finite heap with a fixed pointer graph and root set. A cell stays live until reclaimed.
Each legal step reclaims a live cell with zero count: it is not a root and no edge from the
current live set points to it. For every finite legal schedule, all root-reachable cells stay
live and so do all cells on nonempty directed closed walks, including self-loops. An unreachable
cycle therefore survives. A cell's eligibility to be reclaimed can depend on earlier steps.

The counting rule and cycle limitation are described by A. C. Myers, *Memory Management and
Garbage Collection*, CS 4120 (2022), “Reference counting”, and P. R. Wilson, *Uniprocessor
Garbage Collection Techniques*, IWMM 92, extended version, §§2.1–2.1.1. The fixed-graph
invariant proof is derived here and does not model pointer mutation. -/
theorem reference_counting_safety_and_cycles {live : Finset Cell}
    (run : ReflTransGen (ReferenceCountStep H) Finset.univ live) :
    (∀ v, H.Reachable v → v ∈ live) ∧
    (∀ v, TransGen H.graph.Adj v v → v ∈ live) := by
  constructor
  · apply supported_survives H (S := {v | H.Reachable v}) _ run
    intro v hv
    obtain ⟨r, hr, hpath⟩ := HeapGraph.reachable_iff.mp hv
    cases hpath with
    | refl => exact Or.inl hr
    | tail hru huv => exact Or.inr ⟨_, HeapGraph.reachable_iff.mpr ⟨r, hr, hru⟩, huv⟩
  · apply supported_survives H (S := {v | TransGen H.graph.Adj v v}) _ run
    intro v hv
    obtain ⟨u, hp, huv⟩ := last_pointer H hv
    rcases hp with rfl | hvu
    · exact Or.inr ⟨v, hv, huv⟩
    · exact Or.inr ⟨u, (TransGen.single huv).trans hvu, huv⟩

end Cslib.GarbageCollection
