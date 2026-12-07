/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoas
public import CSLibExt.Algorithms.Lean.DataStructures.VanEmdeBoas
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.VanEmdeBoas.ExcludedMinimum

open Cslib.Algorithms.Lean.RecursiveVanEmdeBoas (universeSize)

abbrev Key (d : Nat) := Fin (universeSize d)

inductive Operation where
  | member | insert | delete | successor

inductive Answer (d : Nat) where
  | member (found : Bool)
  | updated (tree : RecursiveVanEmdeBoas d)
  | successor (key : Option (Key d))

inductive Destination where
  | cluster (index : Nat)
  | summary

def emptyAnswer {d : Nat} (op : Operation) (x : Key d) : Answer d :=
  match op with
  | .member => .member false
  | .insert => .updated (RecursiveVanEmdeBoas.singletonTree x)
  | .delete => .updated .empty
  | .successor => .successor none

def leafAnswer (op : Operation) (least greatest x : Fin 2) : Answer 0 :=
  match op with
  | .member => .member (x == least || x == greatest)
  | .insert => .updated (.leaf (min x least) (max x greatest))
  | .delete => .updated (if least = greatest then .empty else
      let y := if x = least then greatest else least
      .leaf y y)
  | .successor => .successor (if x < least then some least else
      if x < greatest then some greatest else none)

/-- If `x` is the cached minimum `least`, the key promoted to the new minimum: the least key `l`
of the summary's least cluster `h`, combined as `h * universeSize d + l`, or `none` when the
summary is empty; otherwise `x` itself. Only child extrema are read. -/
def deletionKey {d : Nat} (least : Key (d + 1)) (summary : RecursiveVanEmdeBoas d)
    (clusters : Key d → RecursiveVanEmdeBoas d) (x : Key (d + 1)) : Option (Key (d + 1)) :=
  if x = least then
    summary.min?.bind fun h => (clusters h).min?.map fun l => finProdFinEquiv (h, l)
  else some x

def finishDelete {d : Nat} (least greatest x y : Key (d + 1))
    (summary : RecursiveVanEmdeBoas d) (clusters : Key d → RecursiveVanEmdeBoas d) :
    RecursiveVanEmdeBoas (d + 1) :=
  let least' := if x = least then y else least
  let greatest' := if y = greatest then
    (summary.max?.bind fun h => (clusters h).max?.map fun l =>
      finProdFinEquiv (h, l)).getD least'
    else greatest
  .node least' greatest' summary clusters

def hasLarger {d : Nat} (t : RecursiveVanEmdeBoas d) (x : Key d) : Bool :=
  t.max?.any fun greatest => decide (x < greatest)

/-- `Runs op t x a calls`: running `op` (membership, insertion, deletion or strict successor) on `t`
at key `x` returns the answer `a`, and `calls` lists its immediate child invocations, into a cluster
or the summary, including trivial ones but not their descendants. Each recursive premise supplies
the result actually used by its parent. Creating an empty cluster's singleton and clearing a
singleton cluster are local. -/
inductive Runs : {d : Nat} → Operation → RecursiveVanEmdeBoas d → Key d → Answer d →
    List Destination → Prop where
  | empty {d : Nat} (op : Operation) (x : Key d) :
      Runs op .empty x (emptyAnswer op x) []
  | leaf (op : Operation) (least greatest x : Fin 2) :
      Runs op (.leaf least greatest) x (leafAnswer op least greatest x) []
  | memberMin {d : Nat} (least greatest : Key (d + 1))
      (summary : RecursiveVanEmdeBoas d) (clusters : Key d → RecursiveVanEmdeBoas d) :
      Runs .member (.node least greatest summary clusters) least (.member true) []
  | memberCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d} {b : Bool}
      {calls : List Destination}
      (different : x ≠ least)
      (child : Runs .member (clusters x.divNat) x.modNat (.member b) calls) :
      Runs .member (.node least greatest summary clusters) x (.member b)
        [.cluster x.divNat.val]
  | insertEmptyCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary summary' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination}
      (empty : clusters (max x least).divNat = .empty)
      (child : Runs .insert summary (max x least).divNat (.updated summary') calls) :
      Runs .insert (.node least greatest summary clusters) x
        (.updated (.node (min x least) (max x greatest) summary'
          (Function.update clusters (max x least).divNat
            (RecursiveVanEmdeBoas.singletonTree (max x least).modNat))))
        [.summary]
  | insertCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary cluster' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination}
      (nonempty : clusters (max x least).divNat ≠ .empty)
      (child : Runs .insert (clusters (max x least).divNat) (max x least).modNat
        (.updated cluster') calls) :
      Runs .insert (.node least greatest summary clusters) x
        (.updated (.node (min x least) (max x greatest) summary
          (Function.update clusters (max x least).divNat cluster')))
        [.cluster (max x least).divNat.val]
  | deleteSingleton {d : Nat} (t : RecursiveVanEmdeBoas d) (x : Key d)
      (extrema : t.min? = some x ∧ t.max? = some x) :
      Runs .delete t x (.updated .empty) []
  | deleteSingletonCluster {d : Nat} {least greatest x y : Key (d + 1)}
      {summary summary' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination}
      (multiple : least ≠ greatest) (promoted : deletionKey least summary clusters x = some y)
      (singletonCluster : (clusters y.divNat).min? = some y.modNat ∧
        (clusters y.divNat).max? = some y.modNat)
      (child : Runs .delete summary y.divNat (.updated summary') calls) :
      Runs .delete (.node least greatest summary clusters) x
        (.updated (finishDelete least greatest x y summary'
          (Function.update clusters y.divNat .empty))) [.summary]
  | deleteCluster {d : Nat} {least greatest x y : Key (d + 1)}
      {summary cluster' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination}
      (multiple : least ≠ greatest) (promoted : deletionKey least summary clusters x = some y)
      (notSingleton : ¬ ((clusters y.divNat).min? = some y.modNat ∧
        (clusters y.divNat).max? = some y.modNat))
      (child : Runs .delete (clusters y.divNat) y.modNat (.updated cluster') calls) :
      Runs .delete (.node least greatest summary clusters) x
        (.updated (finishDelete least greatest x y summary
          (Function.update clusters y.divNat cluster'))) [.cluster y.divNat.val]
  | successorMin {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      (below : x < least) :
      Runs .successor (.node least greatest summary clusters) x (.successor (some least)) []
  | successorCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {out : Option (Key d)} {calls : List Destination}
      (above : least ≤ x) (larger : hasLarger (clusters x.divNat) x.modNat = true)
      (child : Runs .successor (clusters x.divNat) x.modNat (.successor out) calls) :
      Runs .successor (.node least greatest summary clusters) x
        (.successor (out.map fun l => finProdFinEquiv (x.divNat, l))) [.cluster x.divNat.val]
  | successorSummary {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {out : Option (Key d)} {calls : List Destination}
      (above : least ≤ x) (noLarger : hasLarger (clusters x.divNat) x.modNat = false)
      (child : Runs .successor summary x.divNat (.successor out) calls) :
      Runs .successor (.node least greatest summary clusters) x
        (.successor (out.bind fun h => (clusters h).min?.map fun l => finProdFinEquiv (h, l)))
        [.summary]

/-- Standard update preconditions: insert an absent key and delete a present key. -/
def Legal {d : Nat} (op : Operation) (t : RecursiveVanEmdeBoas d) (x : Key d) : Prop :=
  match op with
  | .insert => x ∉ t.contents
  | .delete => x ∈ t.contents
  | _ => True

def Correct {d : Nat} (op : Operation) (t : RecursiveVanEmdeBoas d) (x : Key d)
    (a : Answer d) : Prop :=
  match op, a with
  | .member, .member b => (b = true ↔ x ∈ t.contents)
  | .insert, .updated t' => t'.Valid ∧ t'.contents = Insert.insert x t.contents
  | .delete, .updated t' => t'.Valid ∧ t'.contents = t.contents.erase x
  | .successor, .successor out =>
      (out = none ↔ ∀ y ∈ t.contents, y ≤ x) ∧
      (∀ y, out = some y ↔ y ∈ t.contents ∧ x < y ∧
        ∀ z ∈ t.contents, x < z → y ≤ z)
  | _, _ => False

/-- **Recursive van Emde Boas trees with excluded minimum**, over `RecursiveVanEmdeBoas`. At depth
`d` the universe has size `2^(2^d)` (`RecursiveVanEmdeBoas.universeSize_eq_pow`). Every subset has a
valid representation: depth zero uses cached extrema in `Fin 2`; a positive-depth tree is empty or
caches both extrema and keeps its minimum out of its depth-`d` clusters. The summary is a depth-`d`
tree representing exactly the nonempty cluster indices, via `VanEmdeBoas.Valid`. Coordinates are
`Fin.divNat` and `Fin.modNat`, with `x.val = x.divNat.val * universeSize d + x.modNat.val`.

On valid trees, membership and strict successor are total, insertion of an absent key and
deletion of a present key preserve the representation, and every such operational derivation
makes at most one immediate child invocation into a cluster or the summary. This counts even trivial
child invocations, so also bounds non-trivial calls. Empty-cluster singleton creation and
singleton-cluster clearing use no recursive invocation. The bound applies at every invocation,
not to the total number of calls across all depths; no running-time theorem is asserted.

Sources: E. D. Demaine, “Lecture 4: Divide and Conquer: van Emde Boas Trees”, MIT 6.046J,
2015; T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
3rd edition, 2009, §20.3; P. van Emde Boas, R. Kaas and E. Zijlstra, “Design and Implementation
of an Efficient Priority Queue”, *Mathematical Systems Theory* 10, 1977. -/
theorem_wanted recursiveTreeWithExcludedMinimum :
    (∀ (d : Nat) (x : Key (d + 1)),
      x.val = x.divNat.val * universeSize d + x.modNat.val) ∧
    (∀ (d : Nat) (s : Finset (Key d)), ∃ t : RecursiveVanEmdeBoas d, t.Valid ∧ t.contents = s) ∧
    (∀ (d : Nat) (t : RecursiveVanEmdeBoas d) (op : Operation) (x : Key d), t.Valid → Legal op t x →
      (∃ (a : Answer d) (calls : List Destination), Runs op t x a calls) ∧
      ∀ (a : Answer d) (calls : List Destination), Runs op t x a calls →
        Correct op t x a ∧ calls.length ≤ 1)

end Cslib.Algorithms.Lean.VanEmdeBoas.ExcludedMinimum
