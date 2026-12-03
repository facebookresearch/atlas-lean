/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DerivedMutationDistance

/-!
# Tests for the derived-mutation distance and the tree builder

The genealogy `G3` of three haplotypes is the tree `((0, 1), 2)` with one mutation on each of its
four branches; it witnesses that a mutated genealogy with a mutation on every branch exists. Its
distances are computed, they are not symmetric, the coalescence order along the lineage of `0` is
read off its row, and the tree builder rebuilds it in two steps. Without the mutation on the
internal branch (`G3tips`), no pair of haplotypes is mutual nearest. The position-specific
distance of the Li–Stephens model with ancestral/derived emissions is computed at switch
probability `0`.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.DerivedMutationDistance

open Domains.Biology.PopulationGenetics.Coalescent.DerivedMutationDistance
open Cslib.Bioinformatics.Phylogenetics.Splits (avgDist)
open Cslib.Bioinformatics.PopulationStructure

/-! ### A genealogy of three haplotypes -/

/-- The clusters of the tree `((0, 1), 2)`. -/
def clusters3 : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {0, 1}, univ}

/-- The clusters of `((0, 1), 2)` form a binary hierarchy. -/
theorem isBinaryHierarchy_clusters3 :
    MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy univ clusters3 := by
  unfold MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy clusters3
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The tree `((0, 1), 2)` with one mutation on each branch: sites `0`, `1`, `2` on the leaf
branches of `0`, `1`, `2` and site `3` on the branch above the cherry `{0, 1}`. -/
def G3 : MutatedGenealogy 3 4 where
  clusters := clusters3
  isBinaryHierarchy := isBinaryHierarchy_clusters3
  branch := ![{0}, {1}, {2}, {0, 1}]
  branch_mem := by unfold clusters3; decide
  branch_ne_univ := by decide

/-- Every branch of `G3` carries a mutation: the hypothesis of the tree-building part is
satisfiable. -/
theorem G3_everyBranchMutated : G3.EveryBranchMutated := by
  unfold MutatedGenealogy.EveryBranchMutated
  simp only [G3, clusters3]
  decide

/-- The alleles at site `3`, whose mutation lies on the branch above `{0, 1}`: derived in `0` and
`1`, ancestral in `2`. -/
example : G3.allele 0 3 = true ∧ G3.allele 1 3 = true ∧ G3.allele 2 3 = false := by decide

/-- The rows of `0` and `2`: `d(0, 1) = 1`, `d(0, 2) = 2`, `d(2, 0) = d(2, 1) = 1`. -/
theorem G3_distances :
    G3.distance 0 1 = 1 ∧ G3.distance 0 2 = 2 ∧ G3.distance 2 0 = 1 ∧ G3.distance 2 1 = 1 ∧
      G3.distance 1 2 = 2 ∧ G3.distance 1 0 = 1 := by
  decide

/-- The distance is not symmetric: `d(0, 2) = 2` but `d(2, 0) = 1`. -/
example : G3.distance 0 2 ≠ G3.distance 2 0 := by decide

/-- The most recent common ancestors: `{0, 1}` for `0` and `1`, the root for `0` and `2`. -/
theorem G3_mrca : G3.mrca 0 1 = {0, 1} ∧ G3.mrca 0 2 = univ ∧ G3.mrca 0 0 = {0} := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext x
    simp only [MutatedGenealogy.mem_mrca, G3, clusters3]
    revert x
    decide

/-- The path from `0` up to the root carries the mutations of the branches above `{0}` and
`{0, 1}`. -/
example : G3.pathMutations 0 univ = 2 := by
  simp only [MutatedGenealogy.pathMutations, G3, clusters3]
  decide

/-- The proposition on `G3`: `d(0, 2)` is the number of mutations from `0` up to the root. -/
example : G3.distance 0 2 = G3.pathMutations 0 (G3.mrca 0 2) :=
  ((derivedDistance_tree_reconstruction G3).1 0 2)

/-- Along the row of `0`: `1` joins the lineage of `0` before `2`, and the mutation on the branch
above `{0, 1}` makes `d(0, 1) < d(0, 2)`. -/
example : G3.distance 0 1 < G3.distance 0 2 := by
  have h := (derivedDistance_tree_reconstruction G3).2.1 0 1 2
  rw [G3_mrca.1, G3_mrca.2.1] at h
  refine (h ?_).2 ⟨3, ?_, ?_⟩
  · exact (ssubset_iff_of_subset (subset_univ _)).mpr ⟨2, mem_univ _, by decide⟩
  · simp [G3]
  · simp only [G3]
    exact (ssubset_iff_of_subset (subset_univ _)).mpr ⟨2, mem_univ _, by decide⟩

/-! ### The tree builder on `G3` -/

/-- The matrix of `G3`, with real entries. -/
noncomputable def d3 : Fin 3 → Fin 3 → ℝ := fun i j => (G3.distance i j : ℝ)

/-- The initial state: every haplotype is a clade of its own. -/
def init3 : Finset (Finset (Fin 3)) × Finset (Finset (Fin 3)) :=
  (univ.image ({·}), univ.image ({·}))

theorem init3_fst : init3.1 = {{0}, {1}, {2}} := by decide

/-- `{0}` and `{1}` are mutual nearest among the singletons. -/
theorem mutualNearest_01 : IsMutualNearest d3 init3.1 {0} {1} := by
  rw [init3_fst]
  simp only [IsMutualNearest, d3, Nat.cast_lt]
  have := G3_distances
  decide

/-- `{0}` and `{2}` are not mutual nearest among the singletons: `d(0, 1) < d(0, 2)`. -/
example : ¬ IsMutualNearest d3 init3.1 {0} {2} := by
  rw [init3_fst]
  simp only [IsMutualNearest, d3, Nat.cast_lt]
  decide

/-- After the first merge, `{0, 1}` and `{2}` are mutual nearest (vacuously: no other clade). -/
theorem mutualNearest_012 :
    IsMutualNearest d3 (insert ({0} ∪ {1}) ((init3.1.erase {0}).erase {1})) ({0} ∪ {1}) {2} := by
  rw [init3_fst]
  simp only [IsMutualNearest, d3, Nat.cast_lt]
  decide

/-- `{0}` and `{1}` also satisfy the criterion of Speidel et al. on average distances, which
between singletons are the entries of the matrix. -/
example : IsMutualNearestAvg d3 init3.1 {0} {1} := by
  rw [init3_fst]
  have hd := G3_distances
  refine ⟨by decide, by decide, by decide, fun C hC hne => ?_, fun C hC hne => ?_⟩ <;>
  · simp only [mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | simp [avgDist, d3, hd.1, hd.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]

/-- `{0}` and `{2}` do not satisfy it: `2` is not nearest to `0`. -/
example : ¬ IsMutualNearestAvg d3 init3.1 {0} {2} := by
  rintro ⟨-, -, -, h0, -⟩
  have h := h0 {1} (by rw [init3_fst]; decide) (by decide)
  simp only [avgDist, d3, sum_singleton, card_singleton, Nat.cast_one, mul_one, div_one] at h
  rw [G3_distances.1, G3_distances.2.1] at h
  norm_num at h

/-- The builder rebuilds `G3` in two steps: it reaches the state whose only current clade holds
the three haplotypes and whose clades formed are the clusters of `G3`. -/
theorem builder_rebuilds_G3 :
    Relation.ReflTransGen (BuilderStep d3) init3 ({univ}, G3.clusters) := by
  have h1 : BuilderStep d3 init3
      (insert ({0} ∪ {1}) ((init3.1.erase {0}).erase {1}), insert ({0} ∪ {1}) init3.2) :=
    BuilderStep.merge mutualNearest_01
  have h2 := BuilderStep.merge (F := insert ({0} ∪ {1}) init3.2) mutualNearest_012
  have h := (Relation.ReflTransGen.single h1).tail h2
  convert h using 2
  · rw [init3_fst]; decide
  · simp only [G3, clusters3, init3]; decide

/-- The main theorem applies to this run: at the final state no step is possible. -/
example : ∀ σ', ¬ BuilderStep d3 ({univ}, G3.clusters) σ' := by
  intro σ' hs
  cases hs with
  | merge h =>
    obtain ⟨hA, hB, hAB, -⟩ := h
    rw [mem_singleton] at hA hB
    exact hAB (hA.trans hB.symm)

/-- The average distance from the cherry `{0, 1}` to `2` is `(d(0, 2) + d(1, 2)) / 2 = 2`, the
clade-size-weighted average of the rows of `0` and `1`. -/
example : avgDist d3 ({0} ∪ {1}) {2} = 2 := by
  rw [avgDist_union_left d3 {2} (by decide) (by simp) (by simp) (by simp)]
  simp only [avgDist, d3, sum_singleton, card_singleton, Nat.cast_one]
  rw [G3_distances.2.1, G3_distances.2.2.2.2.1]
  norm_num

/-- The average distance from `2` to the cherry `{0, 1}` is the clade-size-weighted average of
the columns of `0` and `1`: `(d(2, 0) + d(2, 1)) / 2 = 1`. -/
example : avgDist d3 {2} ({0} ∪ {1}) = 1 := by
  rw [avgDist_union_right d3 {2} (by decide) (by simp) (by simp) (by simp)]
  simp only [avgDist, d3, sum_singleton, card_singleton, Nat.cast_one]
  rw [G3_distances.2.2.1, G3_distances.2.2.2.1]
  norm_num

/-! ### Without a mutation on the internal branch -/

/-- The tree `((0, 1), 2)` with mutations on the three leaf branches only. -/
def G3tips : MutatedGenealogy 3 3 where
  clusters := clusters3
  isBinaryHierarchy := isBinaryHierarchy_clusters3
  branch := ![{0}, {1}, {2}]
  branch_mem := by unfold clusters3; decide
  branch_ne_univ := by decide

/-- The branch above `{0, 1}` carries no mutation. -/
example : ¬ G3tips.EveryBranchMutated := by
  unfold MutatedGenealogy.EveryBranchMutated
  simp only [G3tips, clusters3]
  decide

/-- Without the mutation on the branch above `{0, 1}`, every distance between two haplotypes is
`1` and no pair of singletons is mutual nearest: the strict criterion needs every branch to carry
a mutation. -/
example : ∀ A ∈ init3.1, ∀ B ∈ init3.1,
    ¬ IsMutualNearest (fun i j => (G3tips.distance i j : ℝ)) init3.1 A B := by
  rw [init3_fst]
  intro A hA B hB
  simp only [mem_insert, mem_singleton] at hA hB
  simp only [IsMutualNearest, Nat.cast_lt]
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> decide

/-! ### The Li–Stephens distance -/

/-- The initial weights and the transitions are those of the Li–Stephens model. -/
example (K : ℕ) (ρ p : ℝ) (k : Fin K) :
    (derivedHmm K ρ p).init k = 1 / K ∧ (derivedHmm K ρ p).trans = LiStephens.trans ρ :=
  ⟨rfl, rfl⟩

/-- The emission weights with ancestral and derived states: `p` only when the target allele is
derived and that of the copied haplotype ancestral. -/
example (p ρ : ℝ) (col : Fin 2 → Bool) (h0 : col 0 = false) (h1 : col 1 = true) :
    (derivedHmm 2 ρ p).emit 0 (col, true) = p ∧ (derivedHmm 2 ρ p).emit 1 (col, true) = 1 - p ∧
      (derivedHmm 2 ρ p).emit 0 (col, false) = 1 - p ∧
        (derivedHmm 2 ρ p).emit 1 (col, false) = 1 - p := by
  simp [derivedHmm, h0, h1]

/-- The target `x = (1, 1, 0)` and the panel `H 0 = (0, 1, 1)`, `H 1 = (1, 1, 1)` on the sites
`0, 1, 2`: `x` is derived and `H 0` ancestral at site `0` only. -/
def x3 : ℕ → Bool := fun t => t < 2

/-- The panel of two reference haplotypes. -/
def H3 : Fin 2 → ℕ → Bool := ![fun t => decide (1 ≤ t), fun _ => true]

/-- At switch probability `0` the position-specific distance is the derived-mutation distance:
`1` to `H 0` and `0` to `H 1`, at every site. -/
example (ℓ : Fin 3) :
    lsDistance 2 0 (1 / 4) x3 H3 ℓ 0 = 1 ∧ lsDistance 2 0 (1 / 4) x3 H3 ℓ 1 = 0 := by
  have hp : (0 : ℝ) < 1 / 4 := by norm_num
  have hp1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hp2 : (1 / 4 : ℝ) ≠ 1 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [lsDistance_zero 2 x3 H3 ℓ 0 hp hp1 hp2]
    norm_cast
  · rw [lsDistance_zero 2 x3 H3 ℓ 1 hp hp1 hp2]
    norm_cast

/-- In the limit of no recombination the position-specific distance from `x3` to `H 0` tends to
`1`. -/
example (ℓ : Fin 3) : Tendsto (fun ρ => lsDistance 2 ρ (1 / 4) x3 H3 ℓ 0) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_lsDistance 2 x3 H3 ℓ 0 (p := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (derivedDistance (fun t : Fin 3 => x3 t) fun t => H3 0 t : ℝ) = 1 := by
    norm_cast
  rwa [h1] at h

end DomainsTest.Biology.PopulationGenetics.Coalescent.DerivedMutationDistance
