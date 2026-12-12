/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.HeapGraph.Observable

/-!
# Tri-color marking and its invariants

A tri-color collection state combines a heap graph, its free-list membership, a color for every
address, and the edge most recently redirected by the mutator. The mutator redirects one outgoing
edge of a reachable node toward an already reachable node. The collector alternates marking and
appending phases: color-only steps do not change the free list or heap shape, while an append step
adds a white node to the free list and redirects its outgoing edges to NIL or free nodes.

White cells have not been discovered, gray cells carry an outstanding marking obligation, and black
cells have been scanned, so their successors have been shaded. Shading changes white to gray and
leaves gray and black unchanged. During a marking phase colors only become darker; an all-white
initial state and whitening black nodes during appending ensure that marking starts with no black
nodes.

The strong tricolor invariant (`StrongTricolorInvariant`) excludes edges from black cells to white
cells. A propagation path starts at a gray cell and follows edges whose targets are white; the
propagation invariant (`PropagationInvariant`) requires such a path to every reachable white cell.
The last-edge invariant (`LastEdgeInvariant`) allows a black-to-white edge only when it is the edge
recorded by the last mutator redirection. These are P1, P2, and P3 of Dijkstra et al. `CC1`
and `CC2` state the two cooperation criteria on collection runs.

## References

* Edsger W. Dijkstra, Leslie Lamport, A. J. Martin, C. S. Scholten, and E. F. M. Steffens,
  “On-the-Fly Garbage Collection: An Exercise in Cooperation”, *Communications of the ACM*
  21(11):966–975, 1978, §§3–5.
-/

@[expose] public section

namespace Cslib.GarbageCollection

open Cslib.IMP Relation

/-- The color of a cell during tri-color marking. White cells are undiscovered, gray cells carry an
outstanding marking obligation, and black cells have been scanned, so their successors have been
shaded. -/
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

/-- The linear order from white through gray to black. -/
instance : LinearOrder MarkColor := LinearOrder.lift' rank (by
  intro a b h
  cases a <;> cases b <;> simp_all [rank])

/-- Shading changes a white cell to gray and leaves a gray or black cell unchanged. -/
def shade : MarkColor → MarkColor
  | .white => .gray
  | .gray => .gray
  | .black => .black

/-- Shading never makes a color lighter. -/
theorem le_shade (c : MarkColor) : c ≤ c.shade := by
  cases c <;> decide

end MarkColor

/-- **Tri-color collection state.** A heap graph together with its cell colors, free-list
membership, distinguished NIL address, and the edge most recently redirected by the mutator. Colors
outside `heap.cells` are ignored. The free-list and NIL consistency conditions are stated separately
by `FreeListReachable`. -/
structure TriColorState (Addr : Type*) where
  /-- The current heap shape and roots. -/
  heap : HeapGraph Addr
  /-- The color of each address; only allocated addresses participate in the invariants. -/
  color : Addr → MarkColor
  /-- Addresses currently on the free list. -/
  free : Set Addr
  /-- The distinguished NIL address. -/
  nil : Addr
  /-- The source and target of the edge most recently redirected by the mutator, if any. -/
  lastMutatorEdge : Option (Addr × Addr)

/-- Two heaps have the same allocated addresses and root addresses. -/
def SameNodesAndRoots {Addr : Type*} (H H' : HeapGraph Addr) : Prop :=
  H.cells = H'.cells ∧ ∀ a, H.IsRoot a ↔ H'.IsRoot a

/-- Two heaps have the same directed edges between addresses. -/
def SameHeapShape {Addr : Type*} (H H' : HeapGraph Addr) : Prop :=
  ∀ a b, H.PointsTo a b ↔ H'.PointsTo a b

/-- Every free-list address is reachable, as when the free list is linked from special roots. -/
def FreeListReachable {Addr : Type*} (s : TriColorState Addr) : Prop :=
  ∀ a, a ∈ s.free → s.heap.ReachableAddr a

/-- Every allocated cell is initially white. -/
def AllWhite {Addr : Type*} (s : TriColorState Addr) : Prop :=
  ∀ a ∈ s.heap.cells, s.color a = .white

/-- No allocated cell is black. In particular, whitening black cells during appending establishes
this condition for the next marking phase. -/
def NoBlack {Addr : Type*} (s : TriColorState Addr) : Prop :=
  ∀ a ∈ s.heap.cells, s.color a ≠ .black

/-- Between two states with the same nodes and roots, no allocated cell becomes lighter. -/
def MarkingMonotone {Addr : Type*} (before after : TriColorState Addr) : Prop :=
  SameNodesAndRoots before.heap after.heap ∧
    ∀ a ∈ before.heap.cells, before.color a ≤ after.color a

/-- A propagation step is a heap edge whose target is white. -/
def PropagationStep {Addr : Type*} (s : TriColorState Addr) (u v : Addr) : Prop :=
  s.heap.PointsTo u v ∧ s.color v = .white

/-- There is a gray address `g` and a walk of one or more edges from `g` to `v`, each with a white
target (so `v` is white). The starting gray address need not be reachable, as in Note 4 of Dijkstra
et al. -/
def PropagationPath {Addr : Type*} (s : TriColorState Addr) (v : Addr) : Prop :=
  ∃ g, s.color g = .gray ∧ Relation.TransGen (PropagationStep s) g v

/-- Extending a propagation path by an edge with a white target gives another propagation path. -/
theorem PropagationPath.tail {Addr : Type*} {s : TriColorState Addr} {u v : Addr}
    (h : PropagationPath s u) (huv : s.heap.PointsTo u v) (hv : s.color v = .white) :
    PropagationPath s v := by
  obtain ⟨g, hg, path⟩ := h
  exact ⟨g, hg, path.tail ⟨huv, hv⟩⟩

/-- **P1, the strong tricolor invariant.** No heap edge leads from a black cell to a white cell. -/
def StrongTricolorInvariant {Addr : Type*} (s : TriColorState Addr) : Prop :=
  ∀ ⦃u v⦄, s.heap.PointsTo u v → s.color u = .black → s.color v ≠ .white

/-- **P2, the propagation invariant.** Every reachable white cell is the endpoint of a propagation
path. -/
def PropagationInvariant {Addr : Type*} (s : TriColorState Addr) : Prop :=
  ∀ v, s.heap.ReachableAddr v → s.color v = .white → PropagationPath s v

/-- **P3, the last-edge invariant.** Every black-to-white edge equals the source and target recorded
by `lastMutatorEdge`; when it is `none`, there is no black-to-white edge. `MutatorStep` updates this
field to the edge it redirects. -/
def LastEdgeInvariant {Addr : Type*} (s : TriColorState Addr) : Prop :=
  ∀ ⦃u v⦄, s.heap.PointsTo u v → s.color u = .black → s.color v = .white →
    s.lastMutatorEdge = some (u, v)

/-- If every root is gray or black, the strong tricolor invariant P1 implies the propagation
invariant P2. This is Corollary 1 of Dijkstra et al. -/
theorem StrongTricolorInvariant.propagationInvariant {Addr : Type*} {s : TriColorState Addr}
    (hP1 : StrongTricolorInvariant s)
    (hroots : ∀ r, s.heap.IsRoot r → s.color r ≠ .white) : PropagationInvariant s := by
  intro v hv hwhite
  obtain ⟨r, hr, path⟩ := HeapGraph.reachableAddr_iff_reflTransGen.mp hv
  induction path with
  | refl => exact (hroots r hr hwhite).elim
  | @tail u v path huv ih =>
      by_cases hu : s.color u = .white
      · exact (ih (HeapGraph.reachableAddr_iff_reflTransGen.mpr ⟨r, hr, path⟩) hu).tail huv hwhite
      · have huBlack : s.color u ≠ .black := fun hblack => hP1 huv hblack hwhite
        have huGray : s.color u = .gray := by
          cases hcolor : s.color u with
          | white => exact (hu hcolor).elim
          | gray => rfl
          | black => exact (huBlack hcolor).elim
        exact ⟨u, huGray, .single ⟨huv, hwhite⟩⟩

/-- Redirecting one outgoing edge of a reachable node toward an already reachable node. The
allocated addresses and roots are unchanged, the old edge is removed, the new edge is inserted, and
all other pointer edges are preserved. -/
def MutatorRedirect {Addr : Type*} (H H' : HeapGraph Addr)
    (source oldTarget newTarget : Addr) : Prop :=
  H.ReachableAddr source ∧ H.ReachableAddr newTarget ∧ H.PointsTo source oldTarget ∧
    SameNodesAndRoots H H' ∧
    ∀ a b, H'.PointsTo a b ↔
      (a = source ∧ b = newTarget) ∨
        (H.PointsTo a b ∧ ¬(a = source ∧ b = oldTarget))

/-- A mutator step redirects one edge, leaves the free list and NIL unchanged, and records the new
edge as the most recent mutator redirection. A concrete collector may additionally constrain the
color update, for example by shading a target atomically with the redirection. -/
def MutatorStep {Addr : Type*} (before after : TriColorState Addr)
    (source oldTarget newTarget : Addr) : Prop :=
  MutatorRedirect before.heap after.heap source oldTarget newTarget ∧
    after.free = before.free ∧ after.nil = before.nil ∧
    after.lastMutatorEdge = some (source, newTarget)

/-- Appending a white allocated node to the free list. Nodes and roots are unchanged, the
free-list membership gains the node, the node becomes reachable through the free list, and every
pointer out of it leads only to NIL or a free node. Appending may redirect heap edges in order to
establish those conditions. -/
def AppendStep {Addr : Type*} (before after : TriColorState Addr) (node : Addr) : Prop :=
  node ∈ before.heap.cells ∧ before.color node = .white ∧
    SameNodesAndRoots before.heap after.heap ∧
    after.free = Set.insert node before.free ∧ after.nil = before.nil ∧
    after.color = before.color ∧ after.lastMutatorEdge = before.lastMutatorEdge ∧
    after.heap.ReachableAddr node ∧
    ∀ b, after.heap.PointsTo node b → b = after.nil ∨ b ∈ after.free

/-- The two phases repeatedly executed by the collector. -/
inductive CollectorPhase where
  | marking
  | appending
  deriving DecidableEq, Repr

/-- Atomic actions recorded by a collection run. A general collector step may change colors; CC2
constrains it not to change the heap shape or free list. -/
inductive CollectionAction (Addr : Type*) where
  | mutatorRedirect (source oldTarget newTarget : Addr)
  | collectorStep
  | collectorAppend (node : Addr)

namespace CollectionAction

/-- The state transition denoted by an action. The unrestricted collector step keeps nodes, roots,
NIL, and the most recent mutator edge fixed; CC2 supplies its shape and free-list restrictions. -/
def Holds {Addr : Type*} : CollectionAction Addr → TriColorState Addr → TriColorState Addr → Prop
  | .mutatorRedirect source oldTarget newTarget, before, after =>
      MutatorStep before after source oldTarget newTarget
  | .collectorStep, before, after =>
      SameNodesAndRoots before.heap after.heap ∧ after.nil = before.nil ∧
        after.lastMutatorEdge = before.lastMutatorEdge
  | .collectorAppend node, before, after => AppendStep before after node

end CollectionAction

/-- A run records every state, collector phase, and atomic action. Appending actions occur only
in an appending phase; mutator steps may interleave with either collector phase. -/
structure CollectionRun (Addr : Type*) where
  state : Nat → TriColorState Addr
  phase : Nat → CollectorPhase
  action : Nat → CollectionAction Addr
  step_holds : ∀ n, (action n).Holds (state n) (state (n + 1))
  append_during_phase : ∀ n node, action n = .collectorAppend node → phase n = .appending

/-- The run starts from an all-white marking. -/
def StartsAllWhite {Addr : Type*} (run : CollectionRun Addr) : Prop :=
  AllWhite (run.state 0)

/-- An appending phase begins at step `n`. -/
def BeginsAppending {Addr : Type*} (run : CollectionRun Addr) (n : Nat) : Prop :=
  run.phase n = .appending ∧ (n = 0 ∨ run.phase (n - 1) = .marking)

/-- An appending phase ends after step `n`, when the following step is in a marking phase. -/
def EndsAppending {Addr : Type*} (run : CollectionRun Addr) (n : Nat) : Prop :=
  run.phase n = .appending ∧ run.phase (n + 1) = .marking

/-- `finish` is the first end of an appending phase at or after `start`. -/
def FirstAppendingEnd {Addr : Type*} (run : CollectionRun Addr) (start finish : Nat) : Prop :=
  start ≤ finish ∧ EndsAppending run finish ∧
    ∀ k, start ≤ k → k < finish → ¬EndsAppending run k

/-- **CC1.** Every garbage node present at the beginning of an appending phase is appended
during that phase or the next one. Equivalently, its append action occurs no later than the first
end of the following appending phase. -/
def CC1 {Addr : Type*} (run : CollectionRun Addr) : Prop :=
  ∀ n a, BeginsAppending run n → a ∈ (run.state n).heap.cells →
    ¬(run.state n).heap.ReachableAddr a →
    ∃ currentEnd nextEnd,
      FirstAppendingEnd run n currentEnd ∧
      FirstAppendingEnd run (currentEnd + 1) nextEnd ∧
      ∃ k, n ≤ k ∧ k ≤ nextEnd ∧ run.action k = .collectorAppend a

/-- **CC2.** A collector step other than appending changes neither heap shape nor free-list
membership, while every collector append acts on a garbage node. Together with `CollectionRun`'s
action semantics, appending a garbage node is the collector's only modification of the graph. -/
def CC2 {Addr : Type*} (run : CollectionRun Addr) : Prop :=
  ∀ n, match run.action n with
    | .mutatorRedirect _ _ _ => True
    | .collectorStep =>
        SameHeapShape (run.state n).heap (run.state (n + 1)).heap ∧
          (run.state (n + 1)).free = (run.state n).free
    | .collectorAppend node => ¬(run.state n).heap.ReachableAddr node

end Cslib.GarbageCollection
