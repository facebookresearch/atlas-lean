/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Data.List.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Data.Tree.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic
import Mathlib.Data.List.ProdSigma

/-!
# Undated duplication–transfer–loss reconciliation graphs

A vertex is addressed by its path from the root (`false` is left, `true` right).
`BinaryTree.nil` represents an actual leaf. A leaf map fixes the images of gene leaves;
labelling just the internal vertices therefore specifies a complete mapping. Its event sequence
records each loss separately and in path order. Sharing equal events across minimum-cost mappings
produces an AND/OR graph. Counting its traversals is distinct from counting the mappings.

Sources: R. Mawhorter and R. Libeskind-Hadas, *Hierarchical clustering of maximum parsimony
reconciliations*, BMC Bioinformatics 20:612 (2019), “Maximum parsimony reconciliations” and
“Reconciliation graphs and traversals”, DOI 10.1186/s12859-019-3223-5.
-/

@[expose] public section

namespace DTLReconciliation

/-- A mapping node is the pair of root-to-vertex paths in the gene and species tree, respectively.
The empty path is the root and appending one bit descends one edge.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graph”. -/
abbrev Mapping := List Bool × List Bool

/-- A branching event is a speciation, duplication or transfer. Loss and contemporaneous leaf
association are nonbranching and are represented separately.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”. -/
inductive ForkKind where
  | speciation | duplication | transfer
  deriving DecidableEq

/-- At a mapping node a leaf association has no children, a loss follows the indicated species
child, and a branching event sends the two distinct gene children to the given species addresses
in left-to-right gene order. The gene order distinguishes the two orientations of a speciation.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graphs and traversals”. -/
inductive Action where
  | leaf
  | loss (side : Bool)
  | fork (kind : ForkKind) (left right : List Bool)
  deriving DecidableEq

/-- An event node is keyed by its parent mapping, event kind and child associations. Two
occurrences with the same data are one node of the graph, even across different reconciliations.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graph”. -/
abbrev Event := Mapping × Action

/-- Addresses of all vertices of a binary tree below path `p`, including the root at `p`.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”. -/
def addresses (p : List Bool) : BinaryTree Unit → List (List Bool)
  | .nil => [p]
  | .node _ l r => p :: (addresses (p ++ [false]) l ++ addresses (p ++ [true]) r)

/-- Addresses of just the leaves of the binary subtree with root address `p`.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”. -/
def leaves (p : List Bool) : BinaryTree Unit → List (List Bool)
  | .nil => [p]
  | .node _ l r => leaves (p ++ [false]) l ++ leaves (p ++ [true]) r

/-- All assignments of the supplied species vertices to the internal vertices of a binary gene
subtree, with no constraints imposed yet. A leaf has exactly one empty internal labelling.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”; enumeration. -/
def labellings (species : List (List Bool)) : BinaryTree Unit → List (BinaryTree (List Bool))
  | .nil => [.nil]
  | .node _ l r => species.flatMap fun s => (labellings species l).flatMap fun a =>
      (labellings species r).map fun b => .node s a b

/-- Image of a gene subtree root at `g`: its internal label, or its prescribed species at a leaf.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”. -/
def rootImage (leafMap : List Bool → List Bool) (g : List Bool) :
    BinaryTree (List Bool) → List Bool
  | .nil => leafMap g
  | .node s _ _ => s

/-- Follow a word of child directions from species `s` for gene `g`, emitting one loss at each
step's start and none at the final endpoint. The empty word induces no losses.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”. -/
def lossPath (g s : List Bool) : List Bool → List Event
  | [] => []
  | b :: rest => ((g, s), .loss b) :: lossPath g (s ++ [b]) rest

/-- Given a proposed image `s` of the parent and images `a,b` of its ordered children, classify
an admissible internal mapping and return the children's *starting* species associations. Both
children below `s` give speciation exactly across its two distinct child subtrees, and duplication
otherwise. Exactly one below `s` gives transfer only if the other is incomparable with `s`.
Equality counts as below. Every other placement is rejected.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations” and
“Reconciliation graphs and traversals”. -/
def classify (s a b : List Bool) : Option (ForkKind × List Bool × List Bool) :=
  if s.isPrefixOf a && s.isPrefixOf b then
    match (a.drop s.length).head?, (b.drop s.length).head? with
    | some i, some j => if i != j then some (.speciation, s ++ [i], s ++ [j])
        else some (.duplication, s, s)
    | _, _ => some (.duplication, s, s)
  else if s.isPrefixOf a && !(b.isPrefixOf s) then some (.transfer, s, b)
  else if s.isPrefixOf b && !(a.isPrefixOf s) then some (.transfer, a, s)
  else none

/-- The induced preorder event list of a labelled gene subtree at `g`. Reject a leaf image not
among the supplied species leaves or any inadmissible internal placement. Branch events precede
the loss paths and event lists of first the left then the right child.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graphs and traversals”. -/
def eventsAt (speciesLeaves : List (List Bool)) (leafMap : List Bool → List Bool)
    (g : List Bool) : BinaryTree (List Bool) → Option (List Event)
  | .nil => if leafMap g ∈ speciesLeaves then some [((g, leafMap g), .leaf)] else none
  | .node s l r => do
    let gl := g ++ [false]
    let gr := g ++ [true]
    let a := rootImage leafMap gl l
    let b := rootImage leafMap gr r
    let (k, u, v) ← classify s a b
    let le ← eventsAt speciesLeaves leafMap gl l
    let re ← eventsAt speciesLeaves leafMap gr r
    return ((g, s), .fork k u v) ::
      (lossPath gl u (a.drop u.length) ++ le ++ lossPath gr v (b.drop v.length) ++ re)

/-- For finite rooted full binary species and gene trees and a prescribed map on gene leaves,
enumerate each admissible internal labelling with its induced event sequence. Images range over
all species vertices, no ordering of unrelated species vertices is imposed, and each gene leaf
must map to a species leaf. Each edge contributes a loss at every species vertex from its starting
association up to but excluding its endpoint: speciations start below the parent, duplications
at the parent, and transfers at the parent on the staying side and the endpoint on the other.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”. -/
def reconciliations (species gene : BinaryTree Unit) (leafMap : List Bool → List Bool) :
    List (BinaryTree (List Bool) × List Event) :=
  (labellings (addresses [] species) gene).filterMap fun f =>
    (eventsAt (leaves [] species) leafMap [] f).map fun es => (f, es)

/-- The cost of an event sequence is the sum of a charge `d` for each duplication, `t` for each
transfer and `l` for each loss. Speciation and contemporaneous association are free. The DTL model
uses nonnegative charges; the sum itself is defined for any additive monoid.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”. -/
def cost {C : Type*} [AddMonoid C] (d t l : C) (es : List Event) : C :=
  (es.map fun e => match e.2 with
    | .fork .duplication _ _ => d
    | .fork .transfer _ _ => t
    | .loss _ => l
    | _ => 0).sum

/-- Retain all entries with minimum event-sequence cost, including ties, using the supplied
linear order on the additive monoid. For the list from `reconciliations` and ordinary nonnegative
numerical duplication, transfer and loss costs, these are the maximum-parsimony reconciliations:
commutativity of numerical addition makes the sum independent of the order of events.
Sources: Mawhorter and Libeskind-Hadas (2019), “Maximum parsimony reconciliations”. -/
def minimumCost {C : Type*} [AddMonoid C] [LinearOrder C] (d t l : C)
    (rs : List (BinaryTree (List Bool) × List Event)) :
    List (BinaryTree (List Bool) × List Event) :=
  let scored := rs.map fun r => (r, cost d t l r.2)
  (scored.filter fun x => scored.all fun y => decide (x.2 ≤ y.2)).map Prod.fst

/-- The event nodes of the reconciliation graph are the union, without repeated tuples, of the
induced events of the supplied MPRs. Parent and child incidences are recovered from the tuples.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graph”. -/
def graphEvents (mprs : List (BinaryTree (List Bool) × List Event)) : List Event :=
  (mprs.flatMap Prod.snd).eraseDups

/-- The two disjoint sorts of vertices of the reconciliation graph are mappings and events.
Only vertices incident to the graph's event tuples are used.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graph”. -/
inductive Vertex where
  | mapping (m : Mapping)
  | event (e : Event)

/-- For an event collection `es`, a mapping has an arc to each event in `es` at that mapping.
A loss has an arc to the indicated species child at the same gene, a branching event to each
of the two indicated gene-child associations, and a leaf event has no outgoing arc.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graph”. -/
inductive Arc (es : List Event) : Vertex → Vertex → Prop where
  | choose {m a} : (m, a) ∈ es → Arc es (.mapping m) (.event (m, a))
  | loss {g s b} : ((g, s), .loss b) ∈ es →
      Arc es (.event ((g, s), .loss b)) (.mapping (g, s ++ [b]))
  | left {g s k u v} : ((g, s), .fork k u v) ∈ es →
      Arc es (.event ((g, s), .fork k u v)) (.mapping (g ++ [false], u))
  | right {g s k u v} : ((g, s), .fork k u v) ∈ es →
      Arc es (.event ((g, s), .fork k u v)) (.mapping (g ++ [true], v))

private def rank : Vertex → ℕ × ℕ
  | .mapping m => (m.1.length, 2 * m.2.length)
  | .event e => (e.1.1.length, 2 * e.1.2.length + 1)

private def before (x y : Vertex) : Prop :=
  (rank x).1 < (rank y).1 ∨ ((rank x).1 = (rank y).1 ∧ (rank x).2 < (rank y).2)

private theorem rises {es : List Event} {x y : Vertex} (h : Arc es x y) : before x y := by
  cases h <;> simp [before, rank]
  omega

/-- For every collection of undated DTL event tuples and every vertex `v`, there is no nonempty
path of alternating mapping/event arcs from `v` to itself. No optimality or positivity of event
costs is required: a branching event descends in the gene tree, and a loss descends in species.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graph”; proof derived here. -/
theorem graph_acyclic (es : List Event) (v : Vertex) : ¬ Relation.TransGen (Arc es) v v := by
  have grow {x y : Vertex} (p : Relation.TransGen (Arc es) x y) : before x y := by
    induction p with
    | single h => exact rises h
    | tail _ h ih =>
      have h' := rises h
      unfold before at *
      omega
  intro cycle
  simpa [before] using grow cycle

/-- The outgoing event alternatives of a particular mapping, read from the graph's event list.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation graph”. -/
def choices (es : List Event) (m : Mapping) : List Action :=
  es.filterMap fun e => if e.1 = m then some e.2 else none

/-- Extend the child traversal lists supplied by `next` at mapping `m` under one chosen event:
prepend a leaf, prepend a loss to each child traversal, or join each ordered pair of branching
child traversals below its parent event.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation traversal”; derived here. -/
def extend (m : Mapping) (next : Mapping → List (List Event)) (a : Action) :
    List (List Event) :=
  match a with
  | .leaf => [[(m, .leaf)]]
  | .loss b => (next (m.1, m.2 ++ [b])).map ((m, a) :: ·)
  | .fork _ u v =>
    ((next (m.1 ++ [false], u)).product (next (m.1 ++ [true], v))).map
      fun xy => (m, a) :: (xy.1 ++ xy.2)

/-- For an event list without duplicates, enumerate traversals from a specified mapping `m` of
height at most `h` in event nodes. Each traversal is listed in gene-child preorder: choose one
outgoing event, then take all its children. Height zero has no completed traversal, while a leaf
association at positive height contributes one singleton sequence.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation traversal”; bounded enumeration
derived here. -/
def traversals (es : List Event) : ℕ → Mapping → List (List Event)
  | 0, _ => []
  | h + 1, m => (choices es m).flatMap (extend m (traversals es h))

/-- For one event choice at `m`, use a supplied table of child counts: a leaf contributes one,
a loss its unique child count, and a branching event the product for its two children.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation traversal”; derived here. -/
def weight (m : Mapping) (next : Mapping → ℕ) : Action → ℕ
  | .leaf => 1
  | .loss b => next (m.1, m.2 ++ [b])
  | .fork _ u v => next (m.1 ++ [false], u) * next (m.1 ++ [true], v)

/-- For a mapping `m` and positive height, sum over its event children: one for a leaf
association, the child count for loss, and the product of both child counts for a branching
event. At height zero the count is zero. This counts graph choices, not a priori optimal maps.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation traversal”; derived here. -/
def traversalCount (es : List Event) : ℕ → Mapping → ℕ
  | 0, _ => 0
  | h + 1, m => ((choices es m).map (weight m (traversalCount es h))).sum

private theorem extend_length (m : Mapping) (next : Mapping → List (List Event)) (a : Action) :
    (extend m next a).length = weight m (fun n => (next n).length) a := by
  cases a with
  | leaf => rfl
  | loss b => simp only [extend, weight, List.length_map]
  | fork k u v =>
    simp only [extend, weight, List.length_map]
    exact List.length_product _ _

/-- For every event collection, height and starting mapping, the sum-product count equals the
length of the independently expanded list of event-choice traversals. For the duplicate-free
union of MPR events each alternative at a mapping is counted just once.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation traversal”; equality derived here. -/
theorem length_traversals (es : List Event) (h : ℕ) (m : Mapping) :
    (traversals es h m).length = traversalCount es h m := by
  induction h generalizing m with
  | zero => rfl
  | succ h ih => simp only [traversals, traversalCount, List.length_flatMap, extend_length, ih]

/-- `exhausts es h m` checks that every event path from `m` terminates within `h` event levels:
at height zero no outgoing event is permitted; at positive height check every child of every
available event. A contemporaneous association has no children.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation traversal”; finite certificate
derived here. -/
def exhausts (es : List Event) : ℕ → Mapping → Bool
  | 0, m => (choices es m).isEmpty
  | h + 1, m => (choices es m).all fun a => match a with
    | .leaf => true
    | .loss b => exhausts es h (m.1, m.2 ++ [b])
    | .fork _ u v => exhausts es h (m.1 ++ [false], u) && exhausts es h (m.1 ++ [true], v)

/-- Once every outgoing path from a mapping is exhausted at height `h`, allowing any number of
additional event levels produces exactly the same traversals, not merely the same count.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation traversal”; derived here. -/
theorem traversals_stable (es : List Event) (h extra : ℕ) (m : Mapping)
    (done_ : exhausts es h m = true) : traversals es (h + extra) m = traversals es h m := by
  induction h generalizing m with
  | zero =>
    have hn : choices es m = [] := List.nil_of_isEmpty done_
    cases extra <;> simp [traversals, hn]
  | succ h ih =>
    simp only [Nat.succ_add, traversals]
    apply List.flatMap_congr
    intro a ha
    simp only [exhausts, List.all_eq_true] at done_
    have hc := done_ a ha
    cases a with
    | leaf => rfl
    | loss b => simp only [extend, ih _ hc]
    | fork k u v =>
      simp only [Bool.and_eq_true] at hc
      simp only [extend, ih _ hc.1, ih _ hc.2]

/-- For a list of MPRs and their common leaf map, take the distinct mapping nodes where the gene
root is placed. A single-leaf gene tree uses its prescribed leaf association as its root.
Sources: Mawhorter and Libeskind-Hadas (2019), “Reconciliation traversal”, `sources`. -/
def sourceMappings (leafMap : List Bool → List Bool)
    (mprs : List (BinaryTree (List Bool) × List Event)) : List Mapping :=
  (mprs.map fun r => ([], rootImage leafMap [] r.1)).eraseDups

private def cherry : BinaryTree Unit := .node () .nil .nil

private def paired : BinaryTree Unit := .node () cherry cherry

private def leafSpecies (g : List Bool) : List Bool := [g.getLastD false]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
-- The kernel enumerates all mappings and compares their finite event sets with all traversals.
/-- At zero duplication, transfer and loss cost, some finite rooted binary trees and leaf map
have 15 optimal mappings but 17 traversal event sets. Every mapping's event set is represented,
two traversal sets have no preimage, and no bijection between the two finite types exists.
The species tree is `(A,B)` and both cherries of the gene tree have leaf labels `A,B` in order.
The height certificate checks every source, so increasing the enumeration bound changes nothing.
Sources: counterexample derived here from Mawhorter and Libeskind-Hadas (2019), “Maximum
parsimony reconciliations” and “Reconciliation graphs and traversals”. -/
theorem zero_cost_traversal_surplus :
    ∃ (species gene : BinaryTree Unit) (leafMap : List Bool → List Bool) (h : ℕ),
      let rs := minimumCost (0 : ℕ) 0 0 (reconciliations species gene leafMap)
      let es := graphEvents rs
      let starts := sourceMappings leafMap rs
      let maps := (rs.map Prod.fst).toFinset
      let encoded := (rs.map fun r => r.2.toFinset).toFinset
      let walked := ((starts.flatMap (traversals es h)).map List.toFinset).toFinset
      starts.all (exhausts es h) = true ∧ maps.card = 15 ∧ encoded.card = 15 ∧
        walked.card = 17 ∧ encoded ⊆ walked ∧ (walked \ encoded).card = 2 ∧
        ¬ Nonempty (↥maps ≃ ↥walked) := by
  refine ⟨cherry, paired, leafSpecies, 4, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨e⟩
  have eq := Fintype.card_congr e
  simp only [Fintype.card_coe] at eq
  revert eq
  decide

end DTLReconciliation
