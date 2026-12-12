/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.HeapGraph

/-!
# Tri-color marking and its invariants

A tri-color marking assigns every cell of a heap graph one of three colors. White cells have not
been discovered, gray cells carry an outstanding marking obligation, and black cells and their
successors have been processed. Shading changes white to gray and leaves gray and black unchanged.
During a marking phase colors only become darker.

The strong tricolor invariant (`StrongTricolorInvariant`) excludes edges from black cells to white
cells. A propagation path starts at a gray cell and follows edges whose targets are white; the
propagation invariant (`PropagationInvariant`) requires such a path to every reachable white cell.
The last-edge invariant (`LastEdgeInvariant`) allows a black-to-white edge only when it is the most
recent edge placed by the mutator. These are P1, P2, and P3 of Dijkstra et al.

## References

* Edsger W. Dijkstra, Leslie Lamport, A. J. Martin, C. S. Scholten, and E. F. M. Steffens,
  “On-the-Fly Garbage Collection: An Exercise in Cooperation”, *Communications of the ACM*
  21(11):966–975, 1978, §§4–5.
-/

@[expose] public section

namespace Cslib.GarbageCollection

open Cslib.IMP Relation

/-- The color of a cell during tri-color marking. White cells are undiscovered, gray cells carry an
outstanding marking obligation, and black cells and their successors have been processed. -/
inductive MarkColor where
  | white
  | gray
  | black
  deriving DecidableEq, Repr

namespace MarkColor

/-- A numeric measure of darkness: white is lighter than gray, which is lighter than black. -/
def rank : MarkColor → Nat
  | .white => 0
  | .gray => 1
  | .black => 2

/-- `after` is no lighter than `before` when its color rank has not decreased. -/
def NoLighter (before after : MarkColor) : Prop :=
  before.rank ≤ after.rank

/-- Shading changes a white cell to gray and leaves a gray or black cell unchanged. -/
def shade : MarkColor → MarkColor
  | .white => .gray
  | .gray => .gray
  | .black => .black

/-- Shading never makes a color lighter. -/
theorem noLighter_shade (c : MarkColor) : NoLighter c c.shade := by
  cases c <;> simp [NoLighter, shade, rank]

end MarkColor

/-- A coloring assigns a tri-color marking to every allocated cell of `H`. -/
abbrev Coloring {Addr : Type*} (H : HeapGraph Addr) := {a // a ∈ H.cells} → MarkColor

/-- Between two markings of the same heap, no cell becomes lighter. -/
def MarkingMonotone {Addr : Type*} {H : HeapGraph Addr}
    (before after : Coloring H) : Prop :=
  ∀ v, MarkColor.NoLighter (before v) (after v)

/-- A propagation step is a heap edge whose target is white. -/
def PropagationStep {Addr : Type*} (H : HeapGraph Addr) (color : Coloring H)
    (u v : {a // a ∈ H.cells}) : Prop :=
  H.graph.Adj u v ∧ color v = .white

/-- A propagation path starts at a gray cell and follows one or more heap edges, every one of which
has a white target. The starting gray cell need not be reachable. -/
def PropagationPath {Addr : Type*} (H : HeapGraph Addr) (color : Coloring H)
    (v : {a // a ∈ H.cells}) : Prop :=
  ∃ g, color g = .gray ∧ Relation.TransGen (PropagationStep H color) g v

/-- Extending a propagation path by an edge with a white target gives another propagation path. -/
theorem PropagationPath.tail {Addr : Type*} {H : HeapGraph Addr} {color : Coloring H}
    {u v : {a // a ∈ H.cells}} (h : PropagationPath H color u) (huv : H.graph.Adj u v)
    (hv : color v = .white) : PropagationPath H color v := by
  obtain ⟨g, hg, path⟩ := h
  exact ⟨g, hg, path.tail ⟨huv, hv⟩⟩

/-- **P1, the strong tricolor invariant.** No heap edge leads from a black cell to a white cell. -/
def StrongTricolorInvariant {Addr : Type*} (H : HeapGraph Addr) (color : Coloring H) : Prop :=
  ∀ ⦃u v⦄, H.graph.Adj u v → color u = .black → color v ≠ .white

/-- **P2, the propagation invariant.** Every reachable white cell is the endpoint of a propagation
path. -/
def PropagationInvariant {Addr : Type*} (H : HeapGraph Addr) (color : Coloring H) : Prop :=
  ∀ v, H.Reachable v → color v = .white → PropagationPath H color v

/-- **P3, the last-edge invariant.** Every black-to-white edge is the most recent edge placed by the
mutator. `none` means that there is no such distinguished edge and therefore no black-to-white
edge. -/
def LastEdgeInvariant {Addr : Type*} (H : HeapGraph Addr) (color : Coloring H)
    (last : Option ({a // a ∈ H.cells} × {a // a ∈ H.cells})) : Prop :=
  ∀ ⦃u v⦄, H.graph.Adj u v → color u = .black → color v = .white → last = some (u, v)

/-- If every root is gray or black, the strong tricolor invariant P1 implies the propagation
invariant P2. This is Corollary 1 of Dijkstra et al. -/
theorem StrongTricolorInvariant.propagationInvariant {Addr : Type*} {H : HeapGraph Addr}
    {color : Coloring H} (hP1 : StrongTricolorInvariant H color)
    (hroots : ∀ r ∈ H.roots, color r ≠ .white) : PropagationInvariant H color := by
  intro v hv hwhite
  obtain ⟨r, hr, path⟩ := HeapGraph.reachable_iff.mp hv
  induction path with
  | refl => exact (hroots r hr hwhite).elim
  | @tail u v path huv ih =>
      by_cases hu : color u = .white
      · exact (ih (HeapGraph.reachable_iff.mpr ⟨r, hr, path⟩) hu).tail huv hwhite
      · have huBlack : color u ≠ .black := fun hblack => hP1 huv hblack hwhite
        have huGray : color u = .gray := by
          cases hcolor : color u with
          | white => exact (hu hcolor).elim
          | gray => rfl
          | black => exact (huBlack hcolor).elim
        exact ⟨u, huGray, .single ⟨huv, hwhite⟩⟩

end Cslib.GarbageCollection
