/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.VanEmdeBoas
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Recursive van Emde Boas trees

A depth-`d` tree has universe size $u_d = 2^{2^d}$. A nonempty tree caches both extrema;
above depth zero, only the minimum is kept out of the clusters. The summary and the
clusters are themselves trees of the preceding depth. `RecursiveVanEmdeBoas.Valid`
checks the extrema and uses the existing two-level tree's summary and cluster bits
as a view of one recursive layer. The operations do not materialize this view.

The operations take their recursive branch using the caches. In particular, insertion
into an empty cluster and deletion of the only key in a cluster are handled locally;
only the summary needs a recursive update in those cases. This is a functional model,
not a word-RAM implementation or a running-time theorem.

## References

* Erik Demaine, [Lecture 4: Divide and Conquer: van Emde Boas Trees](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/resources/lecture-4-notes/),
  6.046J Design and Analysis of Algorithms, MIT OpenCourseWare, Spring 2015, pp. 2–5:
  “Split Universe into Clusters”, “Recurse”, “Maintain Min and Max”, “Don't store Min
  recursively”, and SUCCESSOR, INSERT, and DELETE.
* Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009, §20.3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

namespace RecursiveVanEmdeBoas

/-- **Universe size at depth `d`.** The depth-zero universe has two keys;
if the size at depth `d` is `m`, the size at depth `d + 1` is `m * m`. -/
def universeSize : Nat → Nat
  | 0 => 2
  | d + 1 => universeSize d * universeSize d

/-- **Closed form for the universe size.** At every natural depth `d`, there are
$2^{2^d}$ keys in the universe (including two keys at depth zero). -/
theorem universeSize_eq_pow (d : Nat) : universeSize d = 2 ^ (2 ^ d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [universeSize, ih, ← Nat.pow_add, ← Nat.mul_two, Nat.pow_succ 2 d]

/-- **Nonzero universe.** At every depth the universe size is positive. -/
instance (d : Nat) : NeZero (universeSize d) :=
  ⟨Nat.ne_of_gt (by rw [universeSize_eq_pow]; exact Nat.pow_pos_iff.mpr (Or.inl (by decide)))⟩

end RecursiveVanEmdeBoas

open RecursiveVanEmdeBoas (universeSize)

/-- **Recursive van Emde Boas tree with excluded minimum.** At any depth `d`, the keys lie in
`Fin (universeSize d)` where $u_d = 2^{2^d}$. An `empty` tree represents no keys and has no
extrema. A nonempty depth-zero `leaf` represents a subset of `{0, 1}` by its two cached
extrema, equal for a singleton. A nonempty `node` of depth `d + 1` caches both extrema and has
a depth-`d` summary and `u_d` depth-`d` clusters. In a valid node the minimum is represented
only by its cache; every other key $x = h u_d + \ell$ is represented by $\ell$ in cluster $h$,
where $h = \lfloor x/u_d\rfloor$ and $\ell = x\bmod u_d$. The summary represents exactly the
indices of nonempty clusters. The raw constructors do not enforce these invariants.

See Erik Demaine, *Lecture 4: Divide and Conquer: van Emde Boas Trees*, pp. 2–5, and
Cormen, Leiserson, Rivest, and Stein, *Introduction to Algorithms*, 3rd ed., §20.3. -/
inductive RecursiveVanEmdeBoas : Nat → Type where
  | empty {d : Nat} : RecursiveVanEmdeBoas d
  | leaf (least greatest : Fin 2) : RecursiveVanEmdeBoas 0
  | node {d : Nat} (least greatest : Fin (universeSize (d + 1)))
      (summary : RecursiveVanEmdeBoas d)
      (clusters : Fin (universeSize d) → RecursiveVanEmdeBoas d) :
      RecursiveVanEmdeBoas (d + 1)

namespace RecursiveVanEmdeBoas

/-- **Cached minimum.** At any depth, return `none` for `empty` and the least-key field
for a `leaf` or `node`; this is the least represented key on valid nonempty trees. -/
def min? : {d : Nat} → RecursiveVanEmdeBoas d → Option (Fin (universeSize d))
  | _, .empty => none
  | _, .leaf least _ => some least
  | _, .node least _ _ _ => some least

/-- **Cached maximum.** At any depth, return `none` for `empty` and the greatest-key field
for a `leaf` or `node`; this is the greatest represented key on valid nonempty trees. -/
def max? : {d : Nat} → RecursiveVanEmdeBoas d → Option (Fin (universeSize d))
  | _, .empty => none
  | _, .leaf _ greatest => some greatest
  | _, .node _ greatest _ _ => some greatest

/-- **Membership in a recursive van Emde Boas tree.** For a key in the tree's universe,
return `false` for an empty tree and compare with both extrema in a leaf. At a node, test
the cached minimum first; otherwise recurse only into the key's cluster on its low half.
The summary and the node's cached maximum do not contribute keys. -/
def member : {d : Nat} → RecursiveVanEmdeBoas d → Fin (universeSize d) → Bool
  | _, .empty, _ => false
  | _, .leaf least greatest, x => x == least || x == greatest
  | _, .node least _ _ clusters, x => x == least || member (clusters x.divNat) x.modNat

/-- **Represented finite set.** At any depth, the contents consist of the keys that pass
`member`: no keys for `empty`, the two extrema (possibly equal) for a leaf, and the
cached minimum together with all keys represented by the clusters for a node. -/
def contents {d : Nat} (t : RecursiveVanEmdeBoas d) : Finset (Fin (universeSize d)) :=
  Finset.univ.filter fun x => t.member x = true

/-- **Representation invariant for a recursive van Emde Boas tree.** Empty trees are valid;
a leaf is valid if its extrema are ordered. For a node, the summary and every cluster must
be valid and the summary must mark exactly the nonempty clusters in the two-level view.
Every key in a cluster must be strictly greater than the cached minimum and at most the
cached maximum. The cached maximum must be the minimum itself or be represented in its
cluster. Thus the minimum is never repeated in a cluster and both extrema are attained. -/
def Valid : {d : Nat} → RecursiveVanEmdeBoas d → Prop
  | _, .empty => True
  | _, .leaf least greatest => least ≤ greatest
  | d + 1, .node least greatest summary clusters =>
    let level : VanEmdeBoas (universeSize d) := ⟨summary.member, fun i => (clusters i).member⟩
    Valid summary ∧ (∀ i, Valid (clusters i)) ∧
      (∀ i, level.summary i = true ↔ ∃ j, level.clusters i j = true) ∧
      (∀ x : Fin (universeSize (d + 1)),
        level.clusters x.divNat x.modNat = true → least < x ∧ x ≤ greatest) ∧
      (greatest = least ∨ level.clusters greatest.divNat greatest.modNat = true)

/-- **Singleton recursive van Emde Boas tree.** At any depth the only key becomes
both cached extrema. At positive depth the summary and all clusters are empty. -/
def singletonTree : {d : Nat} → Fin (universeSize d) → RecursiveVanEmdeBoas d
  | 0, x => .leaf x x
  | _ + 1, x => .node x x .empty fun _ => .empty

/-- **Insertion into a recursive van Emde Boas tree.** The intended input is a valid tree
and a key of its universe not yet represented. In an empty tree the key becomes both
extrema; in a leaf take the smaller minimum and larger maximum. At a node, keep the smaller
of the key and the old minimum in the cache and send the other to its cluster. If that
cluster was empty, make it a singleton and recursively insert its index into the summary;
otherwise recurse into the cluster alone. The maximum is updated using the inserted key. -/
def insert : {d : Nat} → Fin (universeSize d) → RecursiveVanEmdeBoas d → RecursiveVanEmdeBoas d
  | _, x, .empty => singletonTree x
  | _, x, .leaf least greatest => .leaf (min x least) (max x greatest)
  | _, x, .node least greatest summary clusters =>
    let least' := min x least
    let greatest' := max x greatest
    let y := max x least
    let i := y.divNat
    let j := y.modNat
    match clusters i with
    | .empty =>
      .node least' greatest' (insert i summary) (Function.update clusters i (singletonTree j))
    | _ => .node least' greatest' summary (Function.update clusters i (insert j (clusters i)))

/-- **Deletion from a recursive van Emde Boas tree.** The intended input is a valid tree
and a represented key in its universe. Deleting the only key clears the tree, and deleting
from a two-key leaf leaves a singleton. At a node, deleting the minimum first promotes
the minimum of the first nonempty cluster and then removes that promoted key from its
cluster. If the affected cluster loses its only key, clear it and recurse into the summary
to remove its index; otherwise recurse into that cluster alone. If the maximum was removed,
read its replacement from the last remaining cluster, or use the new minimum if no cluster
remains. The function is total, with no correctness claim outside the intended inputs. -/
def delete : {d : Nat} → Fin (universeSize d) → RecursiveVanEmdeBoas d → RecursiveVanEmdeBoas d
  | _, _, .empty => .empty
  | 0, x, .leaf least greatest =>
    if least = greatest then .empty else
      let y := if x.val = least.val then greatest else least
      .leaf y y
  | d + 1, x, .node least greatest summary clusters =>
    if least = greatest then .empty else
      let promoted : Option (Fin (universeSize (d + 1))) := if x = least then
        (summary.min?).bind fun i => (clusters i).min?.map fun j => finProdFinEquiv (i, j)
      else some x
      match promoted with
      | none => .node least greatest summary clusters
      | some y =>
        let least' := if x = least then y else least
        let i := y.divNat
        let j := y.modNat
        let child := clusters i
        let (summary', clusters') :=
          if child.min? == some j && child.max? == some j then
            (delete i summary, Function.update clusters i .empty)
          else (summary, Function.update clusters i (delete j (clusters i)))
        let greatest' := if y = greatest then
          ((summary'.max?).bind fun h => (clusters' h).max?.map fun l =>
            finProdFinEquiv (h, l)).getD least'
        else greatest
        .node least' greatest' summary' clusters'

/-- **Strict successor in a recursive van Emde Boas tree.** For a key in the universe of a
valid tree, find the least represented key strictly above it, or return `none` if there is
none. Return the cached minimum immediately if it exceeds the query. In a leaf the only
other candidate is the cached maximum. At a node the cached maximum of the query's cluster
determines whether to recurse into that cluster or search the summary for the next nonempty
cluster, in which case use that cluster's cached minimum. -/
def successor : {d : Nat} → RecursiveVanEmdeBoas d → Fin (universeSize d) →
    Option (Fin (universeSize d))
  | _, .empty, _ => none
  | _, .leaf least greatest, x =>
    if x < least then some least else if x < greatest then some greatest else none
  | _, .node least _ summary clusters, x =>
    if x < least then some least else
      let i := x.divNat
      let j := x.modNat
      if (clusters i).max?.any (fun greatest => decide (j < greatest)) then
        (successor (clusters i) j).map fun k => finProdFinEquiv (i, k)
      else
        (successor summary i).bind fun h => (clusters h).min?.map fun k => finProdFinEquiv (h, k)

end RecursiveVanEmdeBoas

end Cslib.Algorithms.Lean
