/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree
public import CSLibExt.Bioinformatics.RNA.Nussinov
public import Domains.Biology.Omics.MiRNADuplexScore
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.List.Sublists
public import Mathlib.Logic.Function.Basic

/-!
# Combinatorial RNA design

A secondary structure of an RNA sequence is a set of base pairs `(i, j)`, `i < j`, of complementary
bases, no two sharing a position or crossing (`Cslib.Bioinformatics.RNA.Nussinov.IsStructure` with
no minimum hairpin size; positions are numbered from `0`). A *maximum-size arc set* of a sequence
is a secondary structure with the largest number of pairs, allowing only the pairs `{G, C}` and
`{A, U}`, or also `{G, U}` (`allowedPair`). A sequence is a *design* for a structure `R` when `R` is
its unique maximum-size arc set, and `R` is *designable* when some sequence is a design for it:
the combinatorial RNA design problem of Haleš, Héliou, Maňuch, Ponty and Stacho, in the form of
Jedwab, Petrie and Simon.

When the first and last positions pair, a secondary structure is a rooted ordered tree
(`Cslib.Algorithms.Lean.EulerTourTree.Tree`): each base pair is a vertex with two dots (label
`true`), each unpaired base a leaf with one dot (label `false`), and the children of a pair are the
pairs and bases nested directly beneath it. `arcs` and `numPositions` recover the structure and its
number of positions from the tree. A labelled tree carries `(x, some y)` at a pair `x … y` and
`(x, none)` at an unpaired base `x`; `sequence` reads it off and `shape` forgets the bases.

Jedwab, Petrie and Simon call a tree *P-unsaturated* when its vertices of maximum depth have one dot
and all others two (`IsPUnsaturated`), *floral* (resp. *perfect floral*) when deleting the vertices
of maximum depth leaves a binary (resp. perfect binary) tree (`IsFloral`, `IsPerfectFloral`), and
define the *natural labelling* of a P-unsaturated perfect floral tree (`naturalLabelling`). They
prove that the natural labelling is a design for the tree's structure, and that every
P-unsaturated floral tree has a design read off a labelled subtree (`IsPruning`) of such a
labelling; this is stated in
`WantedExt.Biology.ComputationalBiology.CombinatorialRNADesignWanted`.

## Main definitions

* `allowedPair`: the pairs `{G, C}` and `{A, U}`, and `{G, U}` in the wobble model.
* `IsMaxArcSet`, `IsDesignFor`, `IsDesignable`: maximum-size arc sets, designs and designable
  structures.
* `foldTree`: the fold of a rooted ordered tree.
* `numPositions`, `arcs`: the positions and the secondary structure of a tree.
* `sequence`, `shape`: the sequence and the unlabelled tree of a labelled tree.
* `vertexData`, `height`, `deleteMaxDepth`: depths, numbers of children, height, and the tree
  left by deleting the vertices of maximum depth.
* `IsPUnsaturated`, `IsFloral`, `IsPerfectFloral`: P-unsaturated, floral and perfect floral trees.
* `naturalLabel`, `naturalLabelling`: the natural labelling.
* `IsPruning`: labelled subtrees, obtained by deleting vertices with their descendants.

## References

* J. Haleš, A. Héliou, J. Maňuch, Y. Ponty and L. Stacho, *Combinatorial RNA design:
  designability and structure-approximating algorithm in Watson–Crick and Nussinov–Jacobson
  energy models*, Algorithmica 79(3) (2017), 835–856.
* J. Jedwab, T. Petrie and S. Simon, *An infinite class of unsaturated rooted trees corresponding
  to designable RNA secondary structures*, Theoretical Computer Science 833 (2020), 147–163,
  Sections 2 and 3, Definitions 2.1–2.3, 3.1 and 3.2.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CombinatorialRNADesign

open Cslib.Algorithms.Lean Cslib.Bioinformatics.RNA.Nussinov
open Domains.Biology.Omics.MiRNADuplexScore (Base)

/-! ### Designs -/

/-- **Allowed base pairs.** The pairs of bases that may form a base pair: `{G, C}` and `{A, U}`, in
either order, and, when `wobble` holds, also `{G, U}` (Jedwab, Petrie and Simon, *Theoret. Comput.
Sci.* 833 (2020) 147–163, Section 1: the Watson–Crick model, and the Nussinov–Jacobson model with
equal scores). -/
def allowedPair (wobble : Bool) : Base → Base → Prop
  | .G, .C | .C, .G | .A, .U | .U, .A => True
  | .G, .U | .U, .G => wobble = true
  | _, _ => False

instance (wobble : Bool) : DecidableRel (allowedPair wobble) := fun a b => by
  cases a <;> cases b <;> unfold allowedPair <;> infer_instance

/-- **Maximum-size arc set.** For a relation `pair` of allowed base pairs, a finite set `P` of
pairs of positions is a maximum-size arc set of the sequence `s` when it is a secondary structure of
`s` whose pairs join allowed bases (`IsStructure pair 0 s P`: pairs `(i, j)` with `i < j`, no two
sharing a position or crossing, positions numbered from `0`), and no such structure has more pairs
(Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833 (2020) 147–163, Definitions 2.1 and 2.2). -/
def IsMaxArcSet (pair : Base → Base → Prop) (s : List Base) (P : Finset (ℕ × ℕ)) : Prop :=
  IsStructure pair 0 s P ∧ ∀ Q, IsStructure pair 0 s Q → Q.card ≤ P.card

/-- **Design for a structure.** For a relation `pair` of allowed base pairs, the sequence `s` is a
design for the set `R` of pairs of positions when `R` is the unique maximum-size arc set of `s`
(Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833 (2020) 147–163, Definition 2.3, after
Haleš, Héliou, Maňuch, Ponty and Stacho, *Algorithmica* 79(3) (2017) 835–856). -/
def IsDesignFor (pair : Base → Base → Prop) (s : List Base) (R : Finset (ℕ × ℕ)) : Prop :=
  ∀ P, IsMaxArcSet pair s P ↔ P = R

/-- **Designable structure.** For a relation `pair` of allowed base pairs, a set `R` of pairs of
the positions `0, …, n - 1` is designable when some sequence of `n` bases is a design for it
(Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833 (2020) 147–163, Definition 2.3, after
Haleš, Héliou, Maňuch, Ponty and Stacho, *Algorithmica* 79(3) (2017) 835–856). -/
def IsDesignable (pair : Base → Base → Prop) (n : ℕ) (R : Finset (ℕ × ℕ)) : Prop :=
  ∃ s : List Base, s.length = n ∧ IsDesignFor pair s R

/-! ### Trees of secondary structures -/

/-- **Fold of a rooted ordered tree.** For `f : α → List β → β`, `foldTree f` sends the tree with
root label `a` and child subtrees `c₁, …, cₖ` to `f a [foldTree f c₁, …, foldTree f cₖ]`. -/
noncomputable def foldTree {α β : Type*} (f : α → List β → β) (t : EulerTourTree.Tree α) : β :=
  EulerTourTree.Tree.rec (motive_1 := fun _ => β) (motive_2 := fun _ => List β)
    (fun a _ bs => f a bs) [] (fun _ _ b bs => b :: bs) t

/-- **Number of positions of a tree.** A tree of a secondary structure, whose vertices are labelled
`true` (two dots: a base pair) or `false` (one dot: an unpaired base), has two positions for each
vertex with two dots and one for each vertex with one dot. -/
noncomputable def numPositions : EulerTourTree.Tree Bool → ℕ :=
  foldTree fun b ns => (if b then 2 else 1) + ns.sum

/-- **Secondary structure of a tree.** The positions of a tree whose vertices are labelled `true`
(two dots) or `false` (one dot) are numbered from `0` in the order in which its sequence is read: a
vertex whose subtree starts at position `k` occupies `k`, then its children's subtrees follow in
order, and a vertex with two dots also occupies the position after them. The secondary structure is
the set of pairs `(k, l)` of the two positions of the vertices with two dots (Jedwab, Petrie and
Simon, *Theoret. Comput. Sci.* 833 (2020) 147–163, Section 2). -/
noncomputable def arcs (t : EulerTourTree.Tree Bool) : Finset (ℕ × ℕ) :=
  (foldTree (fun b (cs : List (ℕ × (ℕ → Finset (ℕ × ℕ)))) =>
    ((if b then 2 else 1) + (cs.map Prod.fst).sum, fun k =>
      (cs.foldl (fun acc c => (acc.1 + c.1, acc.2 ∪ c.2 acc.1)) (k + 1, ∅)).2 ∪
        if b then {(k, k + 1 + (cs.map Prod.fst).sum)} else ∅)) t).2 0

/-- **Sequence of a labelled tree.** A labelled tree carries `(x, some y)` at a vertex with two
dots, a base pair of the bases `x` and `y`, and `(x, none)` at a vertex with one dot, an unpaired
base `x`. Its sequence reads, at each vertex, `x`, then the sequences of the child subtrees in
order, then `y` if the vertex has two dots (Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833
(2020) 147–163, Section 2). -/
noncomputable def sequence : EulerTourTree.Tree (Base × Option Base) → List Base :=
  foldTree fun l ss => l.1 :: ss.flatten ++ l.2.toList

/-- **Unlabelled tree of a labelled tree.** The tree with the same vertices, labelled `true` at the
vertices with two dots (labels `(x, some y)`) and `false` at those with one dot (labels
`(x, none)`). -/
noncomputable def shape : EulerTourTree.Tree (Base × Option Base) → EulerTourTree.Tree Bool :=
  foldTree fun l cs => .node l.2.isSome cs

/-- **Depths, labels and numbers of children.** The list, in preorder, of the triples
`(d, a, k)` of the vertices of a tree: the depth `d`, the length of the path from the root, which
has depth `0`; the label `a`; and the number `k` of children. -/
noncomputable def vertexData {α : Type*} (t : EulerTourTree.Tree α) : List (ℕ × α × ℕ) :=
  foldTree (fun a (fs : List (ℕ → List (ℕ × α × ℕ))) d =>
    (d, a, fs.length) :: (fs.map fun f => f (d + 1)).flatten) t 0

/-- **Height of a tree.** The maximum depth of a vertex. -/
noncomputable def height {α : Type*} (t : EulerTourTree.Tree α) : ℕ :=
  ((vertexData t).map Prod.fst).foldr max 0

/-- **Deleting the vertices of maximum depth.** For a tree of height at least `1`, the tree left by
deleting its vertices of maximum depth: every vertex of smaller depth keeps its label, and keeps its
children unless they have maximum depth. -/
noncomputable def deleteMaxDepth {α : Type*} (t : EulerTourTree.Tree α) :
    EulerTourTree.Tree α :=
  foldTree (fun a (fs : List (ℕ → EulerTourTree.Tree α)) d =>
    .node a (if d + 1 < height t then fs.map fun f => f (d + 1) else [])) t 0

/-- **P-unsaturated tree.** A tree whose vertices are labelled `true` (two dots) or `false` (one
dot) is P-unsaturated when every vertex of maximum depth, necessarily a leaf, has one dot and every
other vertex has two dots (Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833 (2020) 147–163,
Definition 3.1). -/
def IsPUnsaturated (t : EulerTourTree.Tree Bool) : Prop :=
  ∀ v ∈ vertexData t, (v.2.1 = false ↔ v.1 = height t)

/-- **Floral tree.** A tree of height at least `1` is floral when deleting its vertices of maximum
depth leaves a binary tree, one whose vertices have at most two children (Jedwab, Petrie and Simon,
*Theoret. Comput. Sci.* 833 (2020) 147–163, Section 3). -/
def IsFloral (t : EulerTourTree.Tree Bool) : Prop :=
  ∀ v ∈ vertexData (deleteMaxDepth t), v.2.2 ≤ 2

/-- **Perfect floral tree.** A tree of height at least `1` is perfect floral when deleting its
vertices of maximum depth leaves a perfect binary tree: every vertex with children has exactly two,
and every leaf has the maximum depth of that tree (Jedwab, Petrie and Simon, *Theoret. Comput. Sci.*
833 (2020) 147–163, Section 3). -/
def IsPerfectFloral (t : EulerTourTree.Tree Bool) : Prop :=
  ∀ v ∈ vertexData (deleteMaxDepth t),
    v.2.2 = 2 ∨ (v.2.2 = 0 ∧ v.1 = height (deleteMaxDepth t))

noncomputable instance : DecidablePred IsPUnsaturated := fun t => by
  unfold IsPUnsaturated; infer_instance

noncomputable instance : DecidablePred IsFloral := fun t => by
  unfold IsFloral; infer_instance

noncomputable instance : DecidablePred IsPerfectFloral := fun t => by
  unfold IsPerfectFloral; infer_instance

/-! ### The natural labelling -/

/-- **Label of the natural labelling.** In a tree of height `h`, the label of the vertex at depth
`d` that is the `i`-th from the left among the vertices of depth `d`, counting from `0`: a vertex of
depth `h` is the unpaired base `A` if `h` is even and `C` if `h` is odd; a vertex of even depth
`d < h` is the pair `AU` if `i` is even and `UA` if `i` is odd; and a vertex of odd depth `d < h` is
`GC` if `i` is even and `CG` if `i` is odd (Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833
(2020) 147–163, Definition 3.2). -/
def naturalLabel (h d i : ℕ) : Base × Option Base :=
  if d = h then (if Even h then .A else .C, none)
  else if Even d then (if Even i then (.A, some .U) else (.U, some .A))
  else if Even i then (.G, some .C) else (.C, some .G)

/-- **Natural labelling.** The labelled tree that gives each vertex of the tree `t` of height `h`,
at depth `d` and the `i`-th from the left among the vertices of depth `d`, the label
`naturalLabel h d i`. For a P-unsaturated perfect floral tree of height `n + 1` this labels the
vertices of depth `n + 1` with `A` if `n + 1` is even and `C` if it is odd, the other vertices of
even depth from left to right alternately `AU` and `UA`, and those of odd depth alternately `GC` and
`CG` (Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833 (2020) 147–163, Definition 3.2). The
vertices are visited in preorder, which meets the vertices of each depth from left to right, and
`seen d` counts those of depth `d` met so far. -/
noncomputable def naturalLabelling (t : EulerTourTree.Tree Bool) :
    EulerTourTree.Tree (Base × Option Base) :=
  (foldTree (fun _ (fs : List (ℕ → (ℕ → ℕ) → EulerTourTree.Tree (Base × Option Base) × (ℕ → ℕ)))
      d seen =>
    let r := fs.foldl (fun acc f => let x := f (d + 1) acc.2; (acc.1 ++ [x.1], x.2))
      ([], Function.update seen d (seen d + 1))
    (.node (naturalLabel (height t) d (seen d)) r.1, r.2)) t 0 fun _ => 0).1

/-! ### Labelled subtrees -/

/-- **Pruning of a tree.** The tree `τ` is a pruning of the tree `σ` when it is obtained from `σ`
by deleting some vertices together with all their descendants: `τ` has the root of `σ` with its
label, and the child subtrees of the root of `τ` are prunings of some of the child subtrees of the
root of `σ`, taken in the same order. A pruning of a labelled tree is a labelled subtree in the
sense of Jedwab, Petrie and Simon (*Theoret. Comput. Sci.* 833 (2020) 147–163, Corollary 3.4). -/
def IsPruning {α : Type*} (τ σ : EulerTourTree.Tree α) : Prop :=
  foldTree (fun a (ps : List (EulerTourTree.Tree α → Prop)) τ =>
    τ.root = a ∧ ∃ qs : List (EulerTourTree.Tree α → Prop), qs.Sublist ps ∧
      List.Forall₂ (fun c q => q c) τ.children qs) σ τ

end Domains.Biology.ComputationalBiology.CombinatorialRNADesign
