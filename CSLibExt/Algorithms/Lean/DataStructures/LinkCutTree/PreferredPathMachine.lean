/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree
public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A costed pointer model of rooted link-cut trees

Following E. Demaine, MIT 6.851, Lecture 19 (1 May 2012), §§2–3. Each allocated vertex has a
stable handle. Only the auxiliary child pointers and their reverse pointers are stored, not a
second copy of the represented forest. An up-pointer from an auxiliary root is dashed: it
points to the represented parent of the **first vertex in inorder**, not necessarily the
represented parent of the auxiliary root. A rotation transfers this pointer to the new root.
Inorder encodes relative depth; the algorithm never stores or recomputes depth keys.

`step` acts only on the handle table. One unit of `work` represents a bounded block of local
operations: one rotation (including two aggregate repairs), one splay completion, one expose
iteration outside splaying, one left-walk visit, or the fixed overhead of an operation. The
model counts direct record accesses, allocation of one record, and monoid operations on a
constant number of words at unit cost. It does not time Lean arrays, large payloads, or the
specification. Loop fuel is a safety limit obtained from the allocated vertex count; each
iteration consumes one unit of fuel, and reaching zero fails rather than giving a cheap result.

`specStep` independently specifies legality, represented-forest updates and answers using
`LinkCutTree.State`. Its tree searches and path lists are *not* subroutines of `step`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LinkCutTree.SplayForest

variable {M : Type}

/-- **Link-cut vertex record.**
For any payload type, a cell has three optional handles (left, right and up) and two payload
fields (weight and summary). Neither the cell nor the heap of such records requires a monoid.
These fields alone do not certify a tree, an incoming edge weight or a correct cache. In a
represented forest the up-pointer leads to an auxiliary parent or serves as the path-parent at
an auxiliary root. -/
structure Cell (M : Type) where
  left : Option Nat
  right : Option Nat
  up : Option Nat
  weight : M
  summary : M
  deriving DecidableEq

/-- **Link-cut pointer state.** Handles are the indices of allocated cells. A separate counter
records the cumulative number of constant-size local work blocks; it never affects control. -/
structure Heap (M : Type) where
  cells : Array (Cell M) := #[]
  work : Nat := 0
  deriving DecidableEq

variable [Monoid M]

def singletonCell : Cell M := ⟨none, none, none, 1, 1⟩

namespace Heap

def cell (h : Heap M) (x : Nat) : Cell M := h.cells[x]?.getD singletonCell

def writeAt (h : Heap M) (x : Nat) (c : Cell M) : Heap M :=
  { h with cells := h.cells.setIfInBounds x c }

def tick (h : Heap M) : Heap M := { h with work := h.work + 1 }

def setUp (h : Heap M) (x : Option Nat) (u : Option Nat) : Heap M :=
  match x with
  | none => h
  | some i => h.writeAt i { h.cell i with up := u }

def cached (h : Heap M) (x : Option Nat) : M :=
  match x with
  | none => 1
  | some i => (h.cell i).summary

def pull (h : Heap M) (x : Nat) : Heap M :=
  let c := h.cell x
  h.writeAt x { c with summary := h.cached c.left * c.weight * h.cached c.right }

-- The second component is true for a right child. Dashed up-pointers are not rotated.
def parentSide (h : Heap M) (x : Nat) : Option (Nat × Bool) := do
  let p ← (h.cell x).up
  if (h.cell p).left == some x then return (p, false)
  if (h.cell p).right == some x then return (p, true)
  none

def rotate (h : Heap M) (x p : Nat) (right : Bool) : Heap M :=
  let a := h.cell x
  let b := h.cell p
  let t := if right then a.left else a.right
  let h' := match h.parentSide p with
    | some (g, false) => h.writeAt g { h.cell g with left := some x }
    | some (g, true) => h.writeAt g { h.cell g with right := some x }
    | none => h
  let h' := h'.setUp t (some p)
  let h' := h'.writeAt p (if right then { b with right := t, up := some x }
    else { b with left := t, up := some x })
  let h' := h'.writeAt x (if right then { a with left := some p, up := b.up }
    else { a with right := some p, up := b.up })
  ((h'.pull p).pull x).tick

def splayLoop (x : Nat) : Nat → Heap M → Option (Heap M)
  | 0, _ => none
  | k + 1, h =>
    match h.parentSide x with
    | none => some h.tick
    | some (p, d) =>
      match h.parentSide p with
      | none => some ((h.rotate x p d).tick)
      | some (g, e) =>
        if d == e then splayLoop x k ((h.rotate p g e).rotate x p d)
        else splayLoop x k ((h.rotate x p d).rotate x g e)

/-- **Bottom-up handle splay.**
For weights in a monoid, splay a handle bottom up. Within an auxiliary tree, a zig-zig rotates
the parent first and a zig-zag rotates the target first; a last unpaired edge takes one
rotation. Each rotation repairs the two ordered caches and costs one unit; completion costs one
more. The loop returns no heap if its fuel runs out. -/
def splay (h : Heap M) (x : Nat) : Option (Heap M) := splayLoop x (h.cells.size + 1) h

/-- **Preferred-child switch at an auxiliary root.**
With weights in a monoid, set the designated record's right child to the supplied suffix,
recompute its ordered cache and charge one work block. During exposure the designated handle is
an auxiliary root: the detached child's up-pointer becomes a path-parent, and the attached
suffix root's up-pointer becomes an ordinary parent. Neither child needs a pointer write. -/
def splice (h : Heap M) (x : Nat) (suffix : Option Nat) : Heap M :=
  ((h.writeAt x { h.cell x with right := suffix }).pull x).tick

/-- **A preferred-child switch is local.**
For any heap over a monoid, any handle and any optional suffix, the splice increments work by
one. At every other index, lookup in the cell array returns exactly what it returned before. No
validity or allocation hypothesis is needed. -/
theorem splice_frame (h : Heap M) (x : Nat) (suffix : Option Nat) :
    (h.splice x suffix).work = h.work + 1 ∧
    ∀ j ≠ x, (h.splice x suffix).cells[j]? = h.cells[j]? := by
  refine ⟨rfl, fun j hj => ?_⟩
  simp [splice, tick, pull, writeAt, Ne.symm hj]

def exposeLoop (target : Nat) : Nat → Heap M → Nat → Option Nat → Option (Heap M)
  | 0, _, _, _ => none
  | k + 1, h, x, suffix => do
    let h ← h.splay x
    let u := (h.cell x).up
    let h := h.splice x suffix
    match u with
    | none => h.splay target
    | some p => exposeLoop target k h p (some x)

/-- **Physical access in a link-cut forest.**
For weights in a monoid, splay the current handle, save its up-pointer and switch its right
child to the suffix exposed so far. In a represented forest the saved pointer leads to the next
segment; when it is absent, splay the original target in the joined path. Each switch costs a
work block even if no rotation was needed. Exhausted loop fuel gives failure. -/
def expose (h : Heap M) (x : Nat) : Option (Heap M) :=
  exposeLoop x (h.cells.size + 1) h x none

def walkLeft : Nat → Heap M → Nat → Option (Heap M × Nat)
  | 0, _, _ => none
  | k + 1, h, x =>
    match (h.cell x).left with
    | none => some (h.tick, x)
    | some y => walkLeft k h.tick y

end Heap

/-- **Rooted link-cut operations.** Make a fresh singleton; expose a root path; link a root to
a vertex of another tree with a specified edge weight; cut a non-root from its parent; find
the represented root; or query the root-to-vertex edge product. -/
inductive Call (M : Type) where
  | makeTree
  | access (v : Nat)
  | link (v w : Nat) (weight : M)
  | cut (v : Nat)
  | findRoot (v : Nat)
  | pathAggregate (v : Nat)
  deriving DecidableEq

/-- **Link-cut operation answers.** Updates and access acknowledge completion, make-tree and
find-root return one handle, and path-aggregate returns one monoid element. -/
inductive Answer (M : Type) where
  | done
  | vertex (v : Nat)
  | aggregate (a : M)
  deriving DecidableEq

/-- **Costed link-cut operation on handles.**
For weights in a monoid, charge the call overhead and operate on the handle table. Make-tree
appends a singleton. Access exposes the target; a path query exposes it and reads its cache.
Find-root exposes, walks left, then splays the vertex it returns. Link exposes both endpoints
and attaches the second on the left of the first with the new edge weight at the first. Cut
exposes its target, detaches its left subtree and resets the target's weight to the identity.
The pointer machine does not search the represented forest to validate its calls. -/
def step (s : Heap M) (op : Call M) : Option (Heap M × Answer M) := do
  let h := s.tick
  match op with
  | .makeTree => return ({ h with cells := h.cells.push singletonCell }, .vertex h.cells.size)
  | .access v => return (← h.expose v, .done)
  | .pathAggregate v =>
    let h ← h.expose v
    return (h, .aggregate (h.cell v).summary)
  | .findRoot v =>
    let h ← h.expose v
    let (h, r) ← Heap.walkLeft (h.cells.size + 1) h v
    return (← h.splay r, .vertex r)
  | .link v w a =>
    let h ← h.expose v
    let h ← h.expose w
    let h := h.setUp (some w) (some v)
    let h := h.writeAt v { h.cell v with left := some w, weight := a }
    return (h.pull v, .done)
  | .cut v =>
    let h ← h.expose v
    let l ← (h.cell v).left
    let h := h.setUp (some l) none
    let h := h.writeAt v { h.cell v with left := none, weight := 1 }
    return (h.pull v, .done)

/-- **Reference state of a weighted dynamic forest.**
Over a monoid, the reference state records a forest with preferences, a natural-number counter
and a weight for every handle. Their defaults are the empty forest and preferences, zero and
the constant identity function. The record permits other field values: it does not assert that
the counter is fresh or that roots have identity weight. Those properties hold under the
representation conditions. -/
structure Spec (M : Type) [Monoid M] where
  trees : State Nat := ⟨[], []⟩
  count : Nat := 0
  weight : Nat → M := fun _ => 1

/-- **Legal weighted link-cut operation.**
For a monoid of weights, compute legality, updates and answers from the abstract state, not the
pointer heap. Make-tree returns the old count as its handle and increments it. Find-root
returns the represented root; a path query multiplies the stored weights from root to target in
that order, skipping the root and returning the identity on an empty edge path. Thus topology
and preferences alone do not determine the answers. Access and these queries expose the path in
the reference preferences. Link takes a root and a vertex in another tree, exposes both and
makes the new weighted edge preferred. Cut takes a non-root, exposes it and removes its
incoming edge, resetting its weight to the identity. -/
def specStep (s : Spec M) (op : Call M) : Option (Spec M × Answer M) := do
  let f := s.trees
  match op with
  | .makeTree =>
    let v := s.count
    return (⟨{ f with forest := .node v [] :: f.forest }, v + 1, Function.update s.weight v 1⟩,
      .vertex v)
  | .access v =>
    let _ ← findTree v f.forest
    return ({ s with trees := f.access v }, .done)
  | .findRoot v =>
    let t ← findTree v f.forest
    return ({ s with trees := f.access v }, .vertex t.root)
  | .pathAggregate v =>
    let t ← findTree v f.forest
    let p ← rootPath v t
    return ({ s with trees := f.access v }, .aggregate ((p.tail.map s.weight).prod))
  | .link v w a =>
    let tv ← findTree v f.forest
    let tw ← findTree w f.forest
    guard (tv.root = v ∧ v ∉ tw.vertices)
    let pref := ((f.access v).access w).preferred ++ [(w, v)]
    return ({ s with trees := { f.link v w with preferred := pref },
                     weight := Function.update s.weight v a }, .done)
  | .cut v =>
    let t ← findTree v f.forest
    guard (t.root ≠ v)
    let pref := (f.access v).preferred.filter (fun e => e.2 != v)
    return ({ s with trees := { f.cut v with preferred := pref },
                     weight := Function.update s.weight v 1 }, .done)

/-- **Execution of a link-cut history.** Execute calls from left to right, threading either the
reference state or the pointer state and collecting one answer per call. Failure of any step
fails the whole run. Success of the reference run is the legality condition on the history. -/
def replay {S : Type*} (next : S → Call M → Option (S × Answer M)) :
    S → List (Call M) → Option (S × List (Answer M))
  | s, [] => some (s, [])
  | s, op :: ops => do
    let (s', a) ← next s op
    let (s'', as) ← replay next s' ops
    return (s'', a :: as)

/-- **Materializing an auxiliary tree.**
For weights in a monoid, unfold the supplied finite binary tree in the heap. An empty tree
imposes no condition. At each node the handle is allocated, its up-pointer is the supplied
pointer, its children are the roots of the two subtrees, and its weight agrees with the given
weight function. Its summary is the left cache times its weight times the right cache, with
identity for a missing child. Both subtrees are unfolded with this node as parent. The
conditions are local to occurrences: the same handle can occur in both subtrees. -/
def Stores (h : Heap M) (weight : Nat → M) (up : Option Nat) : BinaryTree Nat → Prop
  | .nil => True
  | .node x l r =>
    x < h.cells.size ∧ (h.cell x).up = up ∧ (h.cell x).left = SplayTree.root? l ∧
    (h.cell x).right = SplayTree.root? r ∧ (h.cell x).weight = weight x ∧
    (h.cell x).summary = h.cached (SplayTree.root? l) * weight x * h.cached (SplayTree.root? r) ∧
    Stores h weight (some x) l ∧ Stores h weight (some x) r

def pathParent (f : State Nat) (p : List Nat) (u : Option Nat) : Prop :=
  ∃ t ∈ f.forest, ∃ a, p.head? = some a ∧
    match u with
    | none => t.root = a
    | some x => ParentChild x a t

/-- **Representation by ordered auxiliary trees.**
For a heap and a reference state over a monoid, the reference forest and its preferences must
be valid. The heap's cell count must equal the reference count, and a handle belongs to the
reference forest if and only if it is below that count. Every represented root has identity
weight. For each preferred path there must be an auxiliary tree whose inorder list equals the
path and which the heap stores with the reference weights and the specified up-pointer at its
root. In some represented tree, the first vertex of the path must be its root if that pointer
is absent, or a child of the pointed-to vertex if it is present. It is the partition of the
valid reference forest into preferred paths, together with the inorder equalities and handle
range, that gives disjoint coverage of the allocated handles, not the local storage equations
alone. -/
def Represents (h : Heap M) (s : Spec M) : Prop :=
  s.trees.Valid ∧ h.cells.size = s.count ∧ (∀ x, s.trees.Mem x ↔ x < s.count) ∧
    (∀ t ∈ s.trees.forest, s.weight t.root = 1) ∧
    ∀ p ∈ s.trees.paths, ∃ (t : BinaryTree Nat) (u : Option Nat),
      BinarySearchTree.inorder t = p ∧ Stores h s.weight u t ∧ pathParent s.trees p u

theorem represents_empty : Represents ({} : Heap M) ({} : Spec M) := by
  simp [Represents, State.Valid, State.Mem, State.paths]

private theorem cached_eq_prod (h : Heap M) (w : Nat → M) (t : BinaryTree Nat) (u : Option Nat)
    (hs : Stores h w u t) :
    h.cached (SplayTree.root? t) = ((BinarySearchTree.inorder t).map w).prod := by
  induction t generalizing u with
  | nil => rfl
  | node x l r ihl ihr =>
    obtain ⟨_, _, _, _, _, hc, hl, hr⟩ := hs
    change (h.cell x).summary = _
    rw [hc, ihl _ hl, ihr _ hr, BinarySearchTree.inorder_node]
    simp [mul_assoc]

/-- **Locally maintained caches give the inorder product.**
Let the weights form a monoid. If a nonempty binary tree satisfies the storage relation for a
heap, weight function and root up-pointer, then lookup at its root handle returns an allocated
record whose summary is the product of the weights of the inorder list, in order and with each
occurrence counted. A missing child contributes the identity: the leaf equation uses both
identity laws, and associativity combines the subtree products without reordering them. Neither
commutativity nor balance is required. -/
theorem Stores.root_product {h : Heap M} {w : Nat → M} {u : Option Nat} {x : Nat}
    {l r : BinaryTree Nat} (hs : Stores h w u (.node x l r)) :
    ∃ c, h.cells[x]? = some c ∧
      c.summary = ((BinarySearchTree.inorder (.node x l r)).map w).prod := by
  have hi : x < h.cells.size := hs.1
  have hc : h.cells[x]? = some h.cells[x] := getElem?_pos h.cells x hi
  refine ⟨h.cells[x], hc, ?_⟩
  simpa [Heap.cached, Heap.cell, hc] using cached_eq_prod h w (.node x l r) u hs

end Cslib.Algorithms.Lean.LinkCutTree.SplayForest
