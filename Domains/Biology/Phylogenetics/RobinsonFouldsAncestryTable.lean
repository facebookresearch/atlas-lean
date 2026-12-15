/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsAncestors
public import Domains.Biology.Phylogenetics.RobinsonFouldsCherryMatches
import Mathlib.Tactic.FinCases

/-!
# The four ancestry entries of a unit-marker leaf

The table distinguishes the leaf itself, the cherry parent, the occurrence
root, and its triple junction when there is one. It uses the identical parent
map of the explicit tree code.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open Function

/-- **Represent an internal gadget vertex in either occurrence location.**

Source: derived here. -/
def gadgetVertex {n m : ℕ} (s : Slot n m) (v : Fin 7) : Vertex n m :=
  match s with
  | .inl a => .inr (.inl (a, v))
  | .inr (j, i) => .inr (.inr (j, .inr (i, v)))

/-- **The cherry parent of a leaf position.** This has index one or two in the gadget.

Source: derived here. -/
def cherryNode (b : Bool) (k : Fin 4) : Fin 7 := gadgetParent b (gadgetLeaf k)

/-- **The containing junction, or the hub for a left occurrence.**

Source: derived here. -/
def occurrenceParent {n m : ℕ} : Slot n m → Vertex n m
  | .inl _ => hub
  | .inr (j, _) => junction j

/-- **The first four ancestors of a designated leaf.** Index zero is the leaf itself.

Source: derived here. -/
def ancestryEntry {n m : ℕ} (b : Bool) (x : LeafId n m) (i : Fin 4) : Vertex n m :=
  if i.val = 0 then leafVertex x else
    match x with
    | .inl _ => hub
    | .inr (.inl j) => if i.val = 1 then junction j else hub
    | .inr (.inr (s, k)) =>
      if i.val = 1 then gadgetVertex s (cherryNode (slotPattern b s) k)
      else if i.val = 2 then gadgetVertex s 0 else occurrenceParent s

/-- **The ancestry table computes the actual parent iterate.**

Source: derived here. -/
theorem ancestryEntry_eq_iterate {n m : ℕ} (b : Bool) (x : LeafId n m) (i : Fin 4) :
    ancestryEntry b x i = (vertexParent b)^[i.val] (leafVertex x) := by
  rcases x with u | j | ⟨s | ⟨j, r⟩, k⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases k <;> cases b <;> rfl
  · fin_cases i <;> fin_cases k <;> cases b <;> rfl

/-- **A nonroot child side is the corresponding set of table hits.**

Source: derived here. -/
theorem leaf_descends_iff_ancestryEntry {n m : ℕ} (b : Bool) (x : LeafId n m)
    (v : Vertex n m) (hv : v ≠ hub) :
    leafVertex x ∈ parentDescendants (vertexParent b) v ↔ ∃ i, ancestryEntry b x i = v := by
  simp only [ancestryEntry_eq_iterate, nonrootAncestor_iff b (leafVertex x) v hv]

/-- **The cherry-parent index corresponds to the declared pair of leaf positions.**

Source: derived here. -/
theorem cherryNode_eq_iff_mem {p : Fin 2} {k : Fin 4} {b : Bool} :
    cherryNode b k = (⟨p.val + 1, by omega⟩ : Fin 7) ↔ k ∈ cherryPositions b p := by
  revert b p k
  decide

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
