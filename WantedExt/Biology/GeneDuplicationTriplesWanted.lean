/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
public import CSLibExt.Bioinformatics.Phylogenetics.Splits

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open Cslib.Bioinformatics.Phylogenetics.Splits

/-- A finite rooted binary gene tree with at most one gene leaf per taxon. -/
structure GeneTree (X : Type*) where
  /-- The gene vertices. -/
  V : Type
  /-- There are finitely many vertices. -/
  [fintype : Fintype V]
  /-- The rooted binary tree. -/
  tree : RootedBinTree V
  /-- The injective labelling of its leaves by taxa. -/
  label : {v : V // tree.IsLeaf v} ↪ X

/-- A finite rooted binary species tree with one leaf for each taxon. -/
structure SpeciesTree (X : Type*) where
  /-- The species vertices. -/
  V : Type
  /-- There are finitely many vertices. -/
  [fintype : Fintype V]
  /-- The rooted binary tree. -/
  tree : RootedBinTree V
  /-- The bijection from taxa to species leaves. -/
  leaf : X ≃ {v : V // tree.IsLeaf v}

attribute [instance] GeneTree.fintype SpeciesTree.fintype

open Classical in
/-- The gene-to-species leaf map, extended to internal vertices by the species root.
Only its values on leaves enter the LCA reconciliation. -/
noncomputable def leafMap {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (v : G.V) : S.V :=
  if h : G.tree.IsLeaf v then (S.leaf (G.label ⟨v, h⟩)).val else S.tree.root

open Classical in
/-- The leaves descending from `u`, as a cluster of the parent-map tree. -/
noncomputable def leafCluster {V : Type*} [Fintype V] (T : RootedBinTree V)
    (u : V) : Finset V :=
  Finset.univ.filter fun x => T.IsLeaf x ∧ T.Le x u

open Classical in
/-- The descendant-leaf clusters of the same rooted tree. -/
noncomputable def leafClusters {V : Type*} [Fintype V] (T : RootedBinTree V) :
    Finset (Finset V) :=
  Finset.univ.image (leafCluster T)

/-- `t` is a displayed triple of three distinct leaves whose least common ancestor is `u`. -/
def TripAt {V : Type*} [Fintype V] (T : RootedBinTree V) (u : V)
    (t : Triplet V) : Prop :=
  T.IsLeaf t.x ∧ T.IsLeaf t.y ∧ T.IsLeaf t.z ∧
    t.x ≠ t.y ∧ t.x ≠ t.z ∧ t.y ≠ t.z ∧
    DisplaysTriplet (leafClusters T) t ∧
    T.Le t.x u ∧ T.Le t.y u ∧ T.Le t.z u ∧
    ∀ v, T.Le t.x v → T.Le t.y v → T.Le t.z v → T.Le u v

/-- A vertex is triple-inconsistent when at least one of its gene triples is absent
from the species tree, after applying the leaf labelling. -/
def IsTripleInconsistent {X : Type*} (G : GeneTree X) (S : SpeciesTree X)
    (u : G.V) : Prop :=
  ∃ t : Triplet G.V, TripAt G.tree u t ∧
    ¬ DisplaysTriplet (leafClusters S.tree)
      ⟨leafMap G S t.x, leafMap G S t.y, leafMap G S t.z⟩

/-- The duplication cost of a finite family of gene trees `G i` with a species tree `S`, for given
maps `M i` from the vertices of each `G i` to those of `S`: the sum over `i` of the gene-duplication
cost `gd` of `M i`. -/
noncomputable def duplicationCost {X ι : Type*} [Fintype ι] (G : ι → GeneTree X)
    (S : SpeciesTree X) (M : (i : ι) → (G i).V → S.V) : ℤ :=
  ∑ i, gd (G i).tree S.tree (M i)

open Classical in
/-- The collection's number of triple-inconsistent vertices. Each vertex contributes
once, regardless of how many of its triples conflict with the species tree. -/
noncomputable def tripleInconsistencyCost {X ι : Type*} [Fintype ι]
    (G : ι → GeneTree X) (S : SpeciesTree X) : ℤ :=
  ∑ i, ((Finset.univ.filter (IsTripleInconsistent (G i) S)).card : ℤ)

/-- **Gene duplications are rooted-triple inconsistencies.** For finite rooted binary
gene and species trees, with injective gene-leaf labellings and the LCA reconciliation,
every internal gene vertex is a duplication exactly when it is triple-inconsistent.
The existing `IsDup` predicate agrees here with equality of the vertex image and a
child image. Consequently the collection's duplication and triple-inconsistent-vertex
costs agree for every species tree, and both problems have precisely the same minimizing
species trees on the fixed taxon set `X`. The finite index type allows repeated gene trees;
injectivity is required only on each gene tree's leaves.

Source: W.-C. Chang, G. J. Burleigh, D. F. Fernández-Baca and O. Eulenstein,
"An ILP solution for the gene duplication problem", BMC Bioinformatics 12 (Suppl 1),
S14 (2011), Definitions 1–6, Theorem 1 and Corollary 1,
https://doi.org/10.1186/1471-2105-12-s1-s14. -/
public theorem_wanted geneDuplication_iff_tripleInconsistency
    {X ι : Type*} [Fintype ι] (S : SpeciesTree X) (Gs : ι → GeneTree X) :
    (∀ (G : GeneTree X) (M : G.V → S.V),
      IsLCAReconciliation G.tree S.tree (leafMap G S) M →
      ∀ u, ¬ G.tree.IsLeaf u →
        (IsDup G.tree S.tree M u ↔ ∃ c ∈ G.tree.children u, M u = M c) ∧
        (IsDup G.tree S.tree M u ↔ IsTripleInconsistent G S u)) ∧
    (∀ (M : (i : ι) → (Gs i).V → S.V),
      (∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i)) →
      duplicationCost Gs S M = tripleInconsistencyCost Gs S) ∧
    ∀ (M : (i : ι) → (Gs i).V → S.V),
      (∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i)) →
      ((∀ (S' : SpeciesTree X) (M' : (i : ι) → (Gs i).V → S'.V),
        (∀ i, IsLCAReconciliation (Gs i).tree S'.tree (leafMap (Gs i) S') (M' i)) →
        duplicationCost Gs S M ≤ duplicationCost Gs S' M') ↔
      (∀ S' : SpeciesTree X, tripleInconsistencyCost Gs S ≤ tripleInconsistencyCost Gs S'))

end WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted
