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

The collector starts with every allocated cell live. It reclaims a live cell only when no root
reference or pointer from a live cell points to it. Reclaiming a cell removes its contribution to
the counts of its successors. The graph and roots are fixed during reclamation; the state records
which cells remain. Each graph edge denotes one pointer and each root contributes one external
reference. The zero-count rule is independent of reclamation order.
-/

public section

namespace Cslib.GarbageCollection

open Cslib.IMP
open Relation

variable {Addr : Type*} (H : HeapGraph Addr)

local notation "Cell" => ↥H.cells

variable [DecidableEq Addr] [DecidableRel H.graph.Adj] [DecidablePred (· ∈ H.roots)]

/-- The incoming reference count of a cell in a finite heap: one external reference if it is a
root, plus one for each live cell whose pointer targets it. -/
def referenceCount (live : Finset Cell) (v : Cell) : ℕ :=
  (if v ∈ H.roots then 1 else 0) + (live.filter fun u => H.graph.Adj u v).card

/-- Removing a live cell subtracts one from each successor's reference count and does not change
any other count. The additive form avoids truncated subtraction. -/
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

/-- One reference-count reclamation step removes a live cell of count zero, leaving all other
live cells in place. A run is any finite sequence of such choices. -/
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

/-- **Reference-counting safety and retention of cyclic garbage.** In a finite directed heap
with a fixed root set and all allocated cells initially live, consider any finite sequence of
reclamations, each removing a live cell with no root reference and no incoming pointer from any
live cell (`ReferenceCountStep`). Every cell reachable by a pointer walk from a root remains
live. Also every cell on a nonempty directed closed pointer walk remains live, including a
self-loop. In particular, an unreachable cell on a garbage cycle is never reclaimed.

Sources: A. C. Myers, *Memory Management and Garbage Collection*, CS 4120 (2022), section
“Reference counting”; P. R. Wilson, *Uniprocessor garbage collection techniques*, IWMM 92,
extended version, §§2.1–2.1.1. -/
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
