/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TaxonDeletion

/-!
# Tests for species tree estimation under taxon deletion

Unrooted topologies of four-species trees; restrictions of a gene tree and of a species tree;
the i.i.d. deletion model `M_iid(p)`, `0 ≤ p ≤ 1`, as a deletion mechanism, under which complete
data has weight `p ^ n`; a model species tree and two trees that are not; and, for three taxa,
where every model species tree has the same unrooted topology, a statistically consistent
estimator.
-/

@[expose] public section

open Finset Filter Topology

namespace DomainsTest.Biology.PopulationGenetics.TaxonDeletion

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.TaxonDeletion

/-! ### Unrooted topologies -/

/-- The caterpillar `(((0, 1), 2), 3)` and the balanced tree `((0, 1), (2, 3))` have the same
unrooted topology, the quartet `01|23`. -/
example : unrootedTopology (caterpillar 1 1).clusters =
    unrootedTopology (balanced 1 1).clusters := by
  simp only [caterpillar, balanced, SpeciesTree.clusters, SpeciesTree.taxa, unrootedTopology]
  decide

/-- The caterpillar `(((0, 2), 1), 3)` has the unrooted topology `02|13` of the balanced tree
`((0, 2), (1, 3))`, which is not the unrooted topology `01|23` of `(((0, 1), 2), 3)`. -/
example : unrootedTopology
      (SpeciesTree.node (.node (.node (.leaf 0) (.leaf 2) 1) (.leaf 1) 1) (.leaf 3) 0 :
        SpeciesTree 4).clusters =
      unrootedTopology
        (SpeciesTree.node (.node (.leaf 0) (.leaf 2) 1) (.node (.leaf 1) (.leaf 3) 1) 0 :
          SpeciesTree 4).clusters ∧
    unrootedTopology
      (SpeciesTree.node (.node (.node (.leaf 0) (.leaf 2) 1) (.leaf 1) 1) (.leaf 3) 0 :
        SpeciesTree 4).clusters ≠
    unrootedTopology (caterpillar 1 1).clusters := by
  simp only [caterpillar, SpeciesTree.clusters, SpeciesTree.taxa, unrootedTopology]
  decide

/-! ### Restrictions -/

/-- The gene tree `(((0, 1), 2), 3)` restricted to `{0, 2, 3}` is `((0, 2), 3)`. -/
example : restrictClusters {0, 2, 3} (caterpillarTree 0 1 2 3) =
    {{0}, {2}, {3}, {0, 2}, {0, 2, 3}} := by
  decide

/-- With no taxon present there are no observed clusters. -/
example : restrictClusters ∅ (caterpillarTree 0 1 2 3) = ∅ := by
  decide

/-- Restricting `(((0, 1), 2), 3)` to `{0, 1, 3}` suppresses the ancestor of `0, 1, 2`: the
branch above the ancestor of `0, 1` gets the length `y + x`. -/
example (x y : ℝ) : restrictTree {0, 1, 3} (caterpillar x y) =
    some (.node (.node (.leaf 0) (.leaf 1) (y + x)) (.leaf 3) 0) := by
  simp [restrictTree, caterpillar, addRootLength]

/-- Restricting `(((0, 1), 2), 3)` to `{0, 2, 3}` prunes the leaf `1`; the branch above the leaf
`0` records no length. -/
example (x y : ℝ) : restrictTree {0, 2, 3} (caterpillar x y) =
    some (.node (.node (.leaf 0) (.leaf 2) x) (.leaf 3) 0) := by
  simp [restrictTree, caterpillar, addRootLength]

/-- Restricting to no taxon gives no tree. -/
example (x y : ℝ) : restrictTree ∅ (caterpillar x y) = none := by
  simp [restrictTree, caterpillar]

/-! ### Deletion mechanisms -/

/-- The i.i.d. deletion model `M_iid(p)` of Nute et al. (2018), for `0 ≤ p ≤ 1` (Nute et al. take
`0 < p < 1`): each taxon is present independently with probability `p`, whatever the gene
tree. -/
noncomputable def iidDeletion (n : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : Deletion n where
  prob _ Y := p ^ Y.card * (1 - p) ^ (n - Y.card)
  nonneg _ Y := mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (by linarith) _)
  sum_eq_one _ := by rw [Fin.sum_pow_mul_eq_add_pow]; simp

/-- Under `M_iid(p)`, for `0 ≤ p ≤ 1`, complete data has weight `p ^ n` for every species tree: on
a model species tree, all `n` taxa are present for a gene with probability `p ^ n`. -/
example {n : ℕ} (T : SpeciesTree n) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fullDataProb T (iidDeletion n p hp₀ hp₁) = p ^ n := by
  simp [fullDataProb, iidDeletion, ← sum_mul, sum_geneTreeProb_eq_one]

/-- On a model species tree, under `M_iid(p)` for `0 ≤ p ≤ 1`, the observed gene tree has a
probability law: its weights are nonnegative and sum to one. -/
example {n : ℕ} {T : SpeciesTree n} (hT : Admissible T) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∀ g, 0 ≤ obsProb T (iidDeletion n p hp₀ hp₁) g) ∧
      ∑ g, obsProb T (iidDeletion n p hp₀ hp₁) g = 1 :=
  ⟨obsProb_nonneg hT _, sum_obsProb T _⟩

/-! ### Model species trees -/

/-- The caterpillar `(((0, 1), 2), 3)` with positive internal branches is a model species tree;
the length stored at its root is `0`. -/
example : Admissible (caterpillar 1 2) :=
  ⟨by decide, ⟨⟨trivial, trivial, by norm_num⟩, trivial, by norm_num⟩, trivial⟩

/-- A tree in which the species `0` labels two leaves is not a model species tree. -/
example : ¬ Admissible (SpeciesTree.node (.leaf 0) (.leaf 0) 1 : SpeciesTree 2) := by
  rintro ⟨h, -⟩
  revert h
  decide

/-- A caterpillar with a zero internal branch is not a model species tree. -/
example : ¬ Admissible (caterpillar 1 0) := by
  rintro ⟨-, ⟨⟨-, -, h⟩, -⟩, -⟩
  norm_num at h

/-! ### Three taxa: a consistent estimator -/

-- The taxa of a species tree are the labels of its leaves.
private theorem taxa_eq_toFinset_leaves {n : ℕ} (T : SpeciesTree n) :
    T.taxa = T.shape.leaves.toFinset := by
  induction T with
  | leaf i => simp [SpeciesTree.taxa, SpeciesTree.shape,
      MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves]
  | node l r t ihl ihr =>
    simp [SpeciesTree.taxa, SpeciesTree.shape,
      MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree.leaves, ihl, ihr, Multiset.toFinset_add]

-- Each leaf is a cluster.
private theorem singleton_mem_clusters {n : ℕ} (T : SpeciesTree n) {i : Fin n}
    (hi : i ∈ T.taxa) : {i} ∈ T.clusters := by
  induction T with
  | leaf j =>
    simp only [SpeciesTree.taxa, mem_singleton] at hi
    simp [SpeciesTree.clusters, hi]
  | node l r t ihl ihr =>
    simp only [SpeciesTree.taxa, mem_union] at hi
    simp only [SpeciesTree.clusters, mem_insert, mem_union]
    rcases hi with hi | hi
    · exact Or.inr (Or.inl (ihl hi))
    · exact Or.inr (Or.inr (ihr hi))

-- The set of all taxa below the root is a cluster.
private theorem taxa_mem_clusters {n : ℕ} (T : SpeciesTree n) : T.taxa ∈ T.clusters := by
  cases T with
  | leaf i => simp [SpeciesTree.taxa, SpeciesTree.clusters]
  | node l r t => simp [SpeciesTree.taxa, SpeciesTree.clusters]

-- On three taxa, a tree whose clusters contain the singletons and the set of all taxa has every
-- subset of the taxa as a side of a split.
private theorem unrootedTopology_eq_univ_of_three {C : Finset (Finset (Fin 3))}
    (hs : ∀ i, {i} ∈ C) (hu : univ ∈ C) : unrootedTopology C = univ := by
  rw [eq_univ_iff_forall]
  intro A
  simp only [unrootedTopology, mem_union, mem_image]
  have key : ∀ A : Finset (Fin 3),
      A = ∅ ∨ A = univ ∨ (∃ i, A = {i}) ∨ ∃ j, A = univ \ {j} := by
    decide
  rcases key A with rfl | rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inr ⟨univ, hu, by simp⟩
  · exact Or.inl hu
  · exact Or.inl (hs i)
  · exact Or.inr ⟨{j}, hs j, rfl⟩

/-- With three taxa every model species tree has the same unrooted topology, so the estimator
that ignores the data and returns it is statistically consistent under every deletion
mechanism. -/
example (D : Deletion 3) : IsConsistent D fun _ _ => univ := by
  intro T hT
  have htaxa : T.taxa = univ := by
    rw [taxa_eq_toFinset_leaves, hT.1]
    simp
  rw [unrootedTopology_eq_univ_of_three (fun i => singleton_mem_clusters T (htaxa ▸ mem_univ i))
    (htaxa ▸ taxa_mem_clusters T)]
  simp only [estimateProb, ite_true, mul_one, sum_prod_obsProb]
  exact tendsto_const_nhds
