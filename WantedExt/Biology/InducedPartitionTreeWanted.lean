/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits

/-!
# Induced partition trees and the edge map of a supermatrix

Source: O. Chernomor, A. von Haeseler and B. Q. Minh, "Terrace aware data structure for
phylogenomic inference from supermatrices", Systematic Biology 65 (2016), 997–1008,
Background and Eq. (2), https://doi.org/10.1093/sysbio/syw037.
-/

@[expose] public section

namespace WantedExt.Biology.InducedPartitionTreeWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

/-- The vertices of the minimal subtree spanning the leaves in `Y`. In a tree, the distance
equality means that `v` lies on the path between the two selected leaves. -/
def partitionHull {X : Type} [DecidableEq X] (T : UnrootedBinaryTree X) (Y : Finset X) :
    Set T.V :=
  {v | ∃ x ∈ Y, ∃ y ∈ Y,
    T.G.dist (T.label x) v + T.G.dist v (T.label y) = T.G.dist (T.label x) (T.label y)}

/-- `S` is obtained by pruning to `Y` and suppressing degree-two vertices. Its vertices are
exactly the vertices of the spanning subtree whose degree is not two, its labels are the
retained labels, and its edges are paths with only degree-two internal vertices. -/
def IsInducedPartitionTree {X : Type} [DecidableEq X] (T : UnrootedBinaryTree X)
    (Y : Finset X) (S : UnrootedBinaryTree Y) : Prop := by
  classical
  let H := T.G.induce (partitionHull T Y)
  exact ∃ e : S.V ≃ {v : partitionHull T Y // H.degree v ≠ 2},
    (∀ y : Y, (e (S.label y)).1.1 = T.label y.1) ∧
    ∀ u v : S.V, S.G.Adj u v ↔ u ≠ v ∧
      ∃ p : H.Walk (e u).1 (e v).1, p.IsPath ∧
        ∀ w ∈ p.support, w ≠ (e u).1 → w ≠ (e v).1 → H.degree w = 2

/-- `f` is the edge map of `T` onto `S` for `Y`. For every edge `u – v` of `T`, its two sides `A`
and `B`, the taxa on either side of the edge, are nonempty, disjoint and cover `X`. `f` sends the
edge to `none` exactly when `A ∩ Y` or `B ∩ Y` is empty, and otherwise to the edge of `S` whose
two sides are `A ∩ Y` and `B ∩ Y`. Edges are unoriented graph edges; `none` is the formal
no-edge symbol. -/
def IsPartitionEdgeMap {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    (Y : Finset X) (S : UnrootedBinaryTree Y)
    (f : T.G.edgeSet → Option S.G.edgeSet) : Prop :=
  ∀ (u v : T.V) (huv : T.G.Adj u v),
    let A := edgeSide T u v
    let B := edgeSide T v u
    let AY := A.subtype (fun x => x ∈ Y)
    let BY := B.subtype (fun x => x ∈ Y)
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (f ⟨s(u, v), huv⟩ = none ↔ ¬AY.Nonempty ∨ ¬BY.Nonempty) ∧
      (AY.Nonempty → BY.Nonempty → ∃ (p q : S.V) (hpq : S.G.Adj p q),
        f ⟨s(u, v), huv⟩ = some ⟨s(p, q), hpq⟩ ∧
          edgeSide S p q = AY ∧ edgeSide S q p = BY)

/-- Induced trees and edge maps for a family of supermatrix partitions. Only partitions with
at least two taxa have an induced tree; no size condition is imposed on unused partitions. -/
structure SupermatrixPartitionTrees (X : Type) [Fintype X] [DecidableEq X] (k : ℕ)
    (Y : Fin k → Finset X) where
  /-- The induced tree for each species tree and eligible partition. -/
  induced : (T : UnrootedBinaryTree X) → (i : Fin k) →
    2 ≤ (Y i).card → UnrootedBinaryTree (Y i)
  /-- The induced tree has the specified pruning and suppression geometry. -/
  prune_suppress : ∀ T i h, IsInducedPartitionTree T (Y i) (induced T i h)
  /-- The edge map, with `none` representing no edge. -/
  edgeMap : (T : UnrootedBinaryTree X) → (i : Fin k) → (h : 2 ≤ (Y i).card) →
    T.G.edgeSet → Option (induced T i h).G.edgeSet
  /-- The split restriction formula and its well-posedness. -/
  edgeMap_spec : ∀ T i h, IsPartitionEdgeMap T (Y i) (induced T i h) (edgeMap T i h)

/-- Two species trees lie on a partial terrace indexed by a nonempty `J` when their induced
trees agree up to leaf-label-preserving isomorphism on every selected partition. The selected
partitions must have at least two taxa so that these induced trees are defined. -/
def PartialTerrace {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    {Y : Fin k → Finset X} (D : SupermatrixPartitionTrees X k Y)
    (J : Finset (Fin k)) (hJ : ∀ j ∈ J, 2 ≤ (Y j).card)
    (T₁ T₂ : UnrootedBinaryTree X) : Prop :=
  J.Nonempty ∧ ∀ (j : Fin k) (hj : j ∈ J),
    (D.induced T₁ j (hJ j hj)).Iso (D.induced T₂ j (hJ j hj))

/-- Two species trees lie on a full terrace when their induced trees agree up to
leaf-label-preserving isomorphism on every partition. Each partition must have at least two
taxa, as required for the induced-tree definition.
Terrace source: M. J. Sanderson, M. M. McMahon and M. Steel,
"Terraces in phylogenetic tree space", Science 333 (2011), 448–450. -/
def FullTerrace {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    {Y : Fin k → Finset X} (D : SupermatrixPartitionTrees X k Y)
    (hY : ∀ i, 2 ≤ (Y i).card) (T₁ T₂ : UnrootedBinaryTree X) : Prop :=
  ∀ i : Fin k, (D.induced T₁ i (hY i)).Iso (D.induced T₂ i (hY i))

/-- **Induced partition trees and the edge map of a supermatrix.** For finite species `X`
and `k ≥ 2` partition subsets `Y i`, construct `T|Y i` for every unrooted binary species tree
`T` and every partition of at least two taxa by pruning excluded leaves and suppressing
degree-two vertices. Its edge map sends `A|B` to `(A ∩ Y i)|(B ∩ Y i)` when both sides are
nonempty, and to `none` exactly when the restriction is trivial. The nontrivial image is an
edge of the induced tree. Several original edges may map to the same edge after suppression.
`PartialTerrace` compares induced trees on a nonempty selection; `FullTerrace` uses all
partitions, with the same size condition wherever an induced tree is used.

Source: Chernomor, von Haeseler and Minh (2016), Background and Eq. (2),
https://doi.org/10.1093/sysbio/syw037; Sanderson, McMahon and Steel (2011), Science 333,
448–450. -/
public def_wanted inducedPartitionTrees (X : Type) [Fintype X] [DecidableEq X]
    (k : ℕ) (hk : 2 ≤ k) (Y : Fin k → Finset X) : SupermatrixPartitionTrees X k Y

end WantedExt.Biology.InducedPartitionTreeWanted
