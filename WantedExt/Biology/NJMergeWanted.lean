/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoiningRobustness
public import Mathlib.Logic.Relation

/-!
# NJMerge reconstructs the true tree on nearly additive input

E. K. Molloy and T. Warnow, *Statistically consistent divide-and-conquer pipelines for
phylogeny estimation using NJMerge*, Algorithms for Molecular Biology 14 (2019), 14,
Definitions 1–2 and Theorem 3, <https://doi.org/10.1186/s13015-019-0151-x>.

Constraint topologies are stored by both sides of every edge split. Restriction intersects
these sides with the retained labels, discards empty and full sides, and identifies duplicates;
this encodes taking the spanning subtree and suppressing degree-two vertices. Equality of
these split systems is leaf-label-preserving isomorphism. A constraint with at most one label
has the unique topology with no splits, allowing the constraints to shrink during a run.

As in `NeighborJoining.NJRun`, joined leaves are clusters of original taxa, and output
topology is recorded by the clusters formed before at most three leaves remain. The updates
reuse `initialDist`, `qCriterion` and `joinDist`. The correctness conclusion has the same
split formulation as `njRun_splits_of_abs_sub_lt` (Atteson's theorem).
-/

@[expose] public section

namespace WantedExt.Biology.NJMergeWanted

open Finset Cslib.Bioinformatics.Phylogenetics.NeighborJoining

/-- A constraint's leaf set and the sides of all its edge splits, in both orientations. -/
abbrev Constraint (α : Type*) := Finset α × Finset (Finset α)

/-- Realizability by an unrooted binary tree, including the unique topology on zero or one
label. Larger trees use the existing `IsBinaryPhylogeneticTree` model. -/
def IsBinaryConstraint {α : Type*} [DecidableEq α] (T : Constraint α) : Prop := by
  classical
  exact (T.1.card ≤ 1 ∧ T.2 = ∅) ∨
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ι : {x // x ∈ T.1} → Fin n),
      IsBinaryPhylogeneticTree G ι ∧
      ∀ A, A ∈ T.2 ↔ ∃ a b, G.Adj a b ∧ A = (side G ι a b).image Subtype.val

/-- Restrict a split system to `R`, removing empty and full sides and duplicate splits. -/
def restrictSplits {α : Type*} [DecidableEq α] (R : Finset α)
    (B : Finset (Finset α)) : Finset (Finset α) :=
  (B.image (fun A => A ∩ R)).filter (fun A => A.Nonempty ∧ A ≠ R)

/-- Compatibility of two partially overlapping constraint trees: a binary supertree on the
union of their leaf sets restricts to exactly each constraint's topology. -/
def Compatible {α : Type*} [DecidableEq α] (T U : Constraint α) : Prop :=
  ∃ B, IsBinaryConstraint (T.1 ∪ U.1, B) ∧
    restrictSplits T.1 B = T.2 ∧ restrictSplits U.1 B = U.2

/-- Replace either joined leaf by their union cluster in every constraint, suppressing the
resulting degree-two vertices through the split representation. -/
def relabel {X : Type*} [DecidableEq X] (T : Constraint (Finset X))
    (a b : Finset X) : Constraint (Finset X) :=
  let f := fun c => if c = a ∨ c = b then a ∪ b else c
  let R := T.1.image f
  (R, (T.2.image (fun A => A.image f)).filter (fun A => A.Nonempty ∧ A ≠ R))

/-- The current leaves, dissimilarity, formed clusters, and relabeled constraint trees. -/
structure State (X : Type*) (k : ℕ) where
  clusters : Finset (Finset X)
  distance : Finset X → Finset X → ℝ
  formed : Finset (Finset X)
  constraints : Fin k → Constraint (Finset X)

/-- The two NJMerge acceptance tests: no internal split of a common constraint separates
the pair (they are siblings), and after relabeling every pair of constraints is compatible. -/
def Admissible {X : Type*} [DecidableEq X] {k : ℕ} (t : State X k)
    (a b : Finset X) : Prop :=
  (∀ i, a ∈ (t.constraints i).1 → b ∈ (t.constraints i).1 →
    ∀ A ∈ (t.constraints i).2, 2 ≤ A.card → 2 ≤ ((t.constraints i).1 \ A).card →
      (a ∈ A ↔ b ∈ A)) ∧
  ∀ i j, i ≠ j → Compatible (relabel (t.constraints i) a b)
    (relabel (t.constraints j) a b)

/-- One NJMerge iteration: take the first admissible pair in increasing Q order, allowing
arbitrary ordering of ties, perform the Saitou–Nei update, and relabel every constraint. -/
inductive Step {X : Type*} [DecidableEq X] {k : ℕ} : State X k → State X k → Prop
  | join (t : State X k) (a b : Finset X)
      (hcard : 4 ≤ t.clusters.card) (ha : a ∈ t.clusters) (hb : b ∈ t.clusters)
      (hab : a ≠ b) (haccept : Admissible t a b)
      (hmin : ∀ a' ∈ t.clusters, ∀ b' ∈ t.clusters, a' ≠ b' → Admissible t a' b' →
        qCriterion t.clusters t.distance a b ≤ qCriterion t.clusters t.distance a' b') :
      Step t
        ⟨insert (a ∪ b) ((t.clusters.erase a).erase b), joinDist t.distance a b,
          insert (a ∪ b) t.formed, fun i => relabel (t.constraints i) a b⟩

/-- Initialize the distance and constraints on singleton clusters of the original taxa. -/
def initialState {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (D : X → X → ℝ) (T : Fin k → Constraint X) : State X k :=
  ⟨univ.image (fun x => {x}), initialDist D, ∅,
    fun i => ((T i).1.image (fun x => {x}),
      (T i).2.image (fun A => A.image (fun x => {x})))⟩

/-- Every state reached by finitely many NJMerge iterations, including the initial state. -/
def Run {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (D : X → X → ℝ) (T : Fin k → Constraint X) (t : State X k) : Prop :=
  Relation.ReflTransGen Step (initialState D T) t

/-- **NJMerge returns the true tree on nearly additive input** (Molloy–Warnow, Theorem 3).
Let `(G, ι)` be the true unrooted binary tree with positive branch lengths `w`, and let `d`
be its path-length metric. The constraints are binary trees on nonempty, pairwise disjoint
leaf sets covering all taxa, and each agrees with the true tree. Let `D` be a symmetric
zero-diagonal dissimilarity whose error at every pair is strictly less than half the shortest
branch length `μ`; `hμ` and `hmin` specify the minimum over all edges, including pendant edges.
Then every reachable NJMerge prefix has a completed extension, and every completed run
returns exactly the true internal-edge splits. Thus arbitrary choices among tied admissible
pairs cannot lead to failure or an incorrect topology. Binaryness of the true tree is explicit
because neighbor joining produces a binary topology. Branch-length estimates are not asserted.

Source: E. K. Molloy and T. Warnow, *Statistically consistent divide-and-conquer pipelines for
phylogeny estimation using NJMerge*, Algorithms for Molecular Biology 14 (2019), 14,
Definitions 1–2 and Theorem 3, <https://doi.org/10.1186/s13015-019-0151-x>.
The finite taxon set and the usual symmetric, zero-diagonal dissimilarity convention are
explicit. Agreement uses restriction of the full edge-split system; the conclusion follows
the topology convention of `njRun_splits_of_abs_sub_lt`. -/
public theorem_wanted returns_trueTree {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ι : X → V)
    (hT : IsBinaryPhylogeneticTree G ι) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (d D : X → X → ℝ)
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    (μ : ℝ) (hμ : ∀ e ∈ G.edgeSet, μ ≤ w e) (hmin : ∃ e ∈ G.edgeSet, w e = μ)
    (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, |D x y - d x y| < μ / 2)
    (k : ℕ) (T : Fin k → Constraint X)
    (hconstraints : ∀ i, (T i).1.Nonempty ∧ IsBinaryConstraint (T i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (T i).1 (T j).1)
    (hcover : ∀ x, ∃ i, x ∈ (T i).1)
    (hagrees : ∀ i A, A ∈ (T i).2 ↔ ∃ a b, G.Adj a b ∧
      A = side G ι a b ∩ (T i).1 ∧ A.Nonempty ∧ A ≠ (T i).1) :
    ∀ t, Run D T t →
      (∃ u, Relation.ReflTransGen Step t u ∧ u.clusters.card ≤ 3) ∧
      (t.clusters.card ≤ 3 → ∀ A : Finset X,
        (A ∈ t.formed ∨ univ \ A ∈ t.formed) ↔
          ∃ a b, G.Adj a b ∧ a ∉ Set.range ι ∧ b ∉ Set.range ι ∧
            ∀ x, x ∈ A ↔ (G.deleteEdges {s(a, b)}).Reachable (ι x) a)

end WantedExt.Biology.NJMergeWanted
