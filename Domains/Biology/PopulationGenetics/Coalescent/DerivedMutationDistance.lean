/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.Bioinformatics.PopulationStructure.LiStephens
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Derived-mutation distance and tree reconstruction

Speidel, Forest, Shi and Myers (Relate) build the genealogy of a sample of haplotypes from an
asymmetric distance: the number of sites at which one haplotype carries the derived allele and
the other the ancestral one (`derivedDistance`).

A genealogy without recombination is a rooted binary tree on the haplotypes `Fin n`, recorded by
its clusters, the sets of haplotypes below its vertices, which form a binary hierarchy
(`IsBinaryHierarchy`). Under the infinite-sites model each of the `L` sites carries one mutation,
on one branch: the branch above the vertex whose cluster is `branch s`. A haplotype carries the
derived allele at a site exactly when it lies below that branch (`MutatedGenealogy`,
`MutatedGenealogy.allele`), and `MutatedGenealogy.distance` is the matrix of the genealogy.

The tree builder of Relate starts from the haplotypes as clades of their own and repeatedly merges
two *mutual nearest* current clades (`IsMutualNearest`, `BuilderStep`). Speidel et al. state
their criterion (`IsMutualNearestAvg`) on the average distances between clades (`avgDist`), the
matrix maintained by replacing the rows and columns of two merged clades by their
clade-size-weighted averages (`avgDist_union_left`, `avgDist_union_right`).

With recombination the matrix is replaced, at each site, by a rescaled logarithm of the copying
weights of a Li–Stephens hidden Markov model whose emissions distinguish ancestral from derived
alleles (`derivedHmm`, `lsDistance`).

## Main definitions

* `derivedDistance x y`: the number of sites derived in `x` and ancestral in `y`.
* `MutatedGenealogy n L`: a rooted binary tree on `n` haplotypes with one mutation on one branch
  at each of `L` sites; `allele`, `mrca`, `pathMutations`, `distance`, `EveryBranchMutated`.
* `IsMutualNearest`, `IsMutualNearestAvg`, `BuilderStep`: the agglomerative tree builder.
* `derivedHmm`, `lsDistance`: the Li–Stephens model with ancestral/derived emissions and the
  position-specific distance.

## Main result

* `derivedDistance_tree_reconstruction`: the distance from `i` to `j` is the number of mutations
  on the path from `i` up to the most recent common ancestor of `i` and `j`, so that it does not
  decrease as the time at which `j` joins the lineage of `i` grows; when every branch carries a
  mutation, the tree builder always finds a mutual nearest pair, every such pair is a pair of
  siblings, and every run ends with the clusters of the tree; the position-specific distance
  reduces to the count in the limit of no recombination.

## References

* L. Speidel, M. Forest, S. Shi and S. R. Myers, *A method for genome-wide genealogy estimation
  for thousands of samples*, Nat. Genet. 51 (2019), 1321–1329,
  <https://doi.org/10.1038/s41588-019-0484-x>, Online Methods and Supplementary Note (Method
  details), Sections 1, 2.1, 2.3 (Propositions 2.1 and 2.2) and 3.2–3.4, equations (1), (2),
  (12)–(16) and (18)–(21).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.PopulationGenetics.Coalescent.DerivedMutationDistance

open Finset Filter
open scoped Topology
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Cslib.Bioinformatics.Phylogenetics.Splits (avgDist)
open Cslib.MachineLearning.Sequence.HiddenMarkov (HMM pathProb pathProb_eq_prod)
open Cslib.Bioinformatics.PopulationStructure

/-! ### The derived-mutation distance -/

/-- The **derived-mutation distance** from the haplotype `x` to the haplotype `y`, on a finite
set of sites `σ`, with the derived allele coded `true` and the ancestral allele `false`: the
number of sites at which `x` carries the derived allele and `y` the ancestral one. -/
def derivedDistance {σ : Type*} [Fintype σ] (x y : σ → Bool) : ℕ :=
  #{s | x s = true ∧ y s = false}

/-! ### Genealogies with mutations -/

/-- A **mutated genealogy** of `n` haplotypes at `L` sites: a rooted binary tree on the
haplotypes `Fin n`, recorded by its clusters (the sets of haplotypes below its vertices, which
form a binary hierarchy on `Fin n`), with one mutation at each site, on one branch, as under the
infinite-sites model without recombination. The mutation of site `s` lies on the branch above the
vertex whose cluster is `branch s`, which is not the root. -/
structure MutatedGenealogy (n L : ℕ) where
  /-- The clusters of the tree: the sets of haplotypes below its vertices. -/
  clusters : Finset (Finset (Fin n))
  /-- The clusters form a binary hierarchy on all the haplotypes. -/
  isBinaryHierarchy : IsBinaryHierarchy univ clusters
  /-- The cluster of the vertex below the branch that carries the mutation of each site. -/
  branch : Fin L → Finset (Fin n)
  /-- Each mutation lies on a branch of the tree. -/
  branch_mem : ∀ s, branch s ∈ clusters
  /-- No mutation lies above the root. -/
  branch_ne_univ : ∀ s, branch s ≠ univ

namespace MutatedGenealogy

variable {n L : ℕ} (G : MutatedGenealogy n L)

/-- The allele of the haplotype `i` at the site `s` in the mutated genealogy `G`: derived
(`true`) when `i` lies below the branch that carries the mutation of `s`, ancestral (`false`)
otherwise. -/
def allele (i : Fin n) (s : Fin L) : Bool := decide (i ∈ G.branch s)

/-- The cluster of the most recent common ancestor of the haplotypes `i` and `j` in the mutated
genealogy `G`: the haplotypes that lie in every cluster of `G` containing both `i` and `j`. -/
def mrca (i j : Fin n) : Finset (Fin n) := {x | ∀ C ∈ G.clusters, i ∈ C → j ∈ C → x ∈ C}

/-- The number of mutations on the path from the haplotype `i` up to the vertex of cluster `M`
in the mutated genealogy `G`: the number of mutations on the branches above the vertices of
clusters `C` with `i ∈ C ⊂ M`, which are the vertices from `i` up to `M`, `M` excluded. -/
def pathMutations (i : Fin n) (M : Finset (Fin n)) : ℕ :=
  ∑ C ∈ G.clusters with i ∈ C ∧ C ⊂ M, #{s | G.branch s = C}

/-- The derived-mutation distance from the haplotype `i` to the haplotype `j` of the mutated
genealogy `G`: the number of sites derived in `i` and ancestral in `j`. -/
def distance (i j : Fin n) : ℕ := derivedDistance (G.allele i) (G.allele j)

/-- Every branch of the mutated genealogy `G` carries at least one mutation: each cluster of `G`
other than the root is `G.branch s` for some site `s`. -/
def EveryBranchMutated : Prop := ∀ C ∈ G.clusters, C ≠ univ → ∃ s, G.branch s = C

end MutatedGenealogy

/-! ### The agglomerative tree builder -/

/-- The current clades `A` and `B`, distinct members of the partition `P`, are **mutual
nearest** for the matrix `d` when `d a b < d a c` for all `a ∈ A`, `b ∈ B` and `c` in any other
current clade, and `d b a < d b c` for all `b ∈ B`, `a ∈ A` and `c` in any other current
clade. -/
def IsMutualNearest {n : ℕ} (d : Fin n → Fin n → ℝ) (P : Finset (Finset (Fin n)))
    (A B : Finset (Fin n)) : Prop :=
  A ∈ P ∧ B ∈ P ∧ A ≠ B ∧ ∀ C ∈ P, C ≠ A → C ≠ B → ∀ c ∈ C,
    (∀ a ∈ A, ∀ b ∈ B, d a b < d a c) ∧ (∀ b ∈ B, ∀ a ∈ A, d b a < d b c)

/-- The mutual-nearest criterion of Speidel et al. (Supplementary Note, equation (1)) on the
average distances `avgDist d C D` between current clades (equation (2)), the matrix that the
clade-size-weighted averaging of merged rows and columns maintains: the current clades `A` and
`B`, distinct members of `P`, satisfy `avgDist d A B ≤ avgDist d A C` for every current clade
`C ≠ A`, and `avgDist d B A ≤ avgDist d B C` for every current clade `C ≠ B`. -/
def IsMutualNearestAvg {n : ℕ} (d : Fin n → Fin n → ℝ) (P : Finset (Finset (Fin n)))
    (A B : Finset (Fin n)) : Prop :=
  A ∈ P ∧ B ∈ P ∧ A ≠ B ∧ (∀ C ∈ P, C ≠ A → avgDist d A B ≤ avgDist d A C) ∧
    ∀ C ∈ P, C ≠ B → avgDist d B A ≤ avgDist d B C

/-- One step of the **agglomerative tree builder** on the matrix `d`, on the states `(P, F)` made
of the current clades `P` and the clades `F` formed so far: two mutual nearest current clades
`A` and `B` are replaced by the clade `A ∪ B`, which joins the clades formed so far. -/
inductive BuilderStep {n : ℕ} (d : Fin n → Fin n → ℝ) :
    Finset (Finset (Fin n)) × Finset (Finset (Fin n)) →
      Finset (Finset (Fin n)) × Finset (Finset (Fin n)) → Prop
  /-- Merge two mutual nearest current clades. -/
  | merge {P F : Finset (Finset (Fin n))} {A B : Finset (Fin n)} :
      IsMutualNearest d P A B →
        BuilderStep d (P, F) (insert (A ∪ B) ((P.erase A).erase B), insert (A ∪ B) F)

/-! ### The Li–Stephens distance -/

/-- The **Li–Stephens copying model with ancestral and derived emissions** (Speidel et al.,
Supplementary Note, Section 3.2), with weights in a field `R`: the model `LiStephens.hmm K ρ p` of
a target haplotype copying one of `K` reference haplotypes, with a uniform initial copied
haplotype and switch probability `ρ` between consecutive sites, whose emission weights are those
of equation (12): copying the haplotype `k`, the observation `o`, made of the panel's alleles
`o.1` and the target allele `o.2`, has weight `p` when the target allele is derived (`true`) and
that of `k` ancestral (`false`), and `1 - p` otherwise. -/
def derivedHmm {R : Type*} [Field R] (K : ℕ) (ρ p : R) :
    HMM (Fin K) (LiStephens.Obs K Bool) R :=
  { LiStephens.hmm (A := Bool) K ρ p with
    emit := fun k o => if o.2 = true ∧ o.1 k = false then p else 1 - p }

/-- The **position-specific distance** of Speidel et al. (Supplementary Note, equations (16) and
(21)) from the target haplotype `x` to the haplotype `k` of a panel `H` of `K` haplotypes at the
site `ℓ`, the haplotypes being read at the sites `0, …, T`, in the model `derivedHmm K ρ p`:
`(log (K * W) - (T + 1) * log (1 - p)) / log (p / (1 - p))`, where `W` is the joint weight of `x`
and of copying `k` at `ℓ`: the sum of the joint weights of `x` and of the copying paths `z` with
`z ℓ = k`, the quantity `α_k(ℓ) β_k(ℓ)` of equation (19), which Speidel et al. compute by the
forward–backward algorithm. Speidel et al. take the prior probability of copying `k` at `ℓ` to be
`1 / K` (after equation (18)); with it, `K * W` is the likelihood of `x` given that `k` is copied
at `ℓ` (equation (20)), and `log (K * W)` is the logarithm of the posterior probability of copying
`k` at `ℓ` plus a term that depends on `x` and `K` only. -/
noncomputable def lsDistance {K : ℕ} (T : ℕ) (ρ p : ℝ) (x : ℕ → Bool) (H : Fin K → ℕ → Bool)
    (ℓ : Fin (T + 1)) (k : Fin K) : ℝ :=
  (Real.log (K * ∑ z : Fin (T + 1) → Fin K with z ℓ = k,
      pathProb (derivedHmm K ρ p) (LiStephens.obs H x) T z) -
    (T + 1) * Real.log (1 - p)) / Real.log (p / (1 - p))

/-! ### The distance on a genealogy -/

namespace MutatedGenealogy

variable {n L : ℕ} (G : MutatedGenealogy n L)

-- The root is a cluster.
theorem univ_mem_clusters : (univ : Finset (Fin n)) ∈ G.clusters := G.isBinaryHierarchy.1

-- Clusters are nonempty.
theorem nonempty_of_mem_clusters {C : Finset (Fin n)} (hC : C ∈ G.clusters) : C.Nonempty :=
  (G.isBinaryHierarchy.2.1 C hC).1

-- Leaves are clusters.
theorem singleton_mem_clusters (x : Fin n) : ({x} : Finset (Fin n)) ∈ G.clusters :=
  G.isBinaryHierarchy.2.2.1 x (mem_univ x)

-- Two clusters are nested or disjoint.
theorem laminar {C D : Finset (Fin n)} (hC : C ∈ G.clusters) (hD : D ∈ G.clusters) :
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D :=
  G.isBinaryHierarchy.2.2.2.1 C hC D hD

-- Two clusters with a common haplotype are nested.
theorem nested {C D : Finset (Fin n)} (hC : C ∈ G.clusters) (hD : D ∈ G.clusters) {x : Fin n}
    (hxC : x ∈ C) (hxD : x ∈ D) : C ⊆ D ∨ D ⊆ C := by
  rcases G.laminar hC hD with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hxD (disjoint_left.mp h hxC)

-- A cluster with two haplotypes or more splits into two disjoint clusters.
theorem exists_split {C : Finset (Fin n)} (hC : C ∈ G.clusters) (h : 1 < #C) :
    ∃ D₁ ∈ G.clusters, ∃ D₂ ∈ G.clusters, Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = C :=
  G.isBinaryHierarchy.2.2.2.2 C hC h

theorem mem_mrca {i j x : Fin n} :
    x ∈ G.mrca i j ↔ ∀ C ∈ G.clusters, i ∈ C → j ∈ C → x ∈ C := by
  simp [mrca]

theorem mrca_subset {i j : Fin n} {C : Finset (Fin n)} (hC : C ∈ G.clusters) (hi : i ∈ C)
    (hj : j ∈ C) : G.mrca i j ⊆ C :=
  fun _ hx => G.mem_mrca.mp hx C hC hi hj

theorem left_mem_mrca (i j : Fin n) : i ∈ G.mrca i j :=
  G.mem_mrca.mpr fun _ _ hi _ => hi

theorem right_mem_mrca (i j : Fin n) : j ∈ G.mrca i j :=
  G.mem_mrca.mpr fun _ _ _ hj => hj

-- The most recent common ancestor is a vertex of the tree.
theorem mrca_mem_clusters (i j : Fin n) : G.mrca i j ∈ G.clusters := by
  obtain ⟨C₀, hC₀, hmin⟩ := (G.clusters.filter fun C => i ∈ C ∧ j ∈ C).exists_min_image card
    ⟨univ, mem_filter.mpr ⟨G.univ_mem_clusters, mem_univ _, mem_univ _⟩⟩
  rw [mem_filter] at hC₀
  have h : G.mrca i j = C₀ := by
    refine Subset.antisymm (G.mrca_subset hC₀.1 hC₀.2.1 hC₀.2.2) fun x hx => ?_
    refine G.mem_mrca.mpr fun C hC hi hj => ?_
    rcases G.nested hC₀.1 hC hC₀.2.1 hi with h | h
    · exact h hx
    · rw [eq_of_subset_of_card_le h (hmin C (mem_filter.mpr ⟨hC, hi, hj⟩))]
      exact hx
  exact h ▸ hC₀.1

-- A cluster containing `i` misses `j` exactly when it lies strictly below `mrca i j`.
theorem notMem_iff_ssubset_mrca {i j : Fin n} {C : Finset (Fin n)} (hC : C ∈ G.clusters)
    (hi : i ∈ C) : j ∉ C ↔ C ⊂ G.mrca i j := by
  constructor
  · intro hj
    rcases G.nested hC (G.mrca_mem_clusters i j) hi (G.left_mem_mrca i j) with h | h
    · exact (ssubset_iff_of_subset h).mpr ⟨j, G.right_mem_mrca i j, hj⟩
    · exact absurd (h (G.right_mem_mrca i j)) hj
  · intro h hj
    exact not_subset_of_ssubset h (G.mrca_subset hC hi hj)

theorem distance_eq_card (i j : Fin n) :
    G.distance i j = #{s | i ∈ G.branch s ∧ j ∉ G.branch s} := by
  simp [distance, derivedDistance, allele]

theorem pathMutations_eq_card (i : Fin n) (M : Finset (Fin n)) :
    G.pathMutations i M = #{s | i ∈ G.branch s ∧ G.branch s ⊂ M} := by
  rw [card_eq_sum_card_fiberwise (f := G.branch) (t := G.clusters.filter fun C => i ∈ C ∧ C ⊂ M)]
  · refine sum_congr rfl fun C hC => ?_
    rw [mem_filter] at hC
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨⟨h ▸ hC.2.1, h ▸ hC.2.2⟩, h⟩
    · intro h
      exact h.2
  · intro s hs
    exact mem_filter.mpr ⟨G.branch_mem s, (mem_filter.mp hs).2⟩

-- `d(i, j)` counts the mutations on the path from `i` up to `mrca i j`.
theorem distance_eq_pathMutations (i j : Fin n) :
    G.distance i j = G.pathMutations i (G.mrca i j) := by
  rw [distance_eq_card, pathMutations_eq_card]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr_right fun hi => G.notMem_iff_ssubset_mrca (G.branch_mem s) hi

-- When `j` joins the lineage of `i` strictly before `j'`, `d(i, j')` exceeds `d(i, j)` by the
-- number of mutations between the two coalescence events.
theorem distance_eq_add {i j j' : Fin n} (h : G.mrca i j ⊂ G.mrca i j') :
    G.distance i j' = G.distance i j +
      #{s | G.mrca i j ⊆ G.branch s ∧ G.branch s ⊂ G.mrca i j'} := by
  rw [distance_eq_pathMutations, distance_eq_pathMutations, pathMutations_eq_card,
    pathMutations_eq_card, ← card_union_of_disjoint]
  · congr 1
    ext s
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hi, hs⟩
      by_cases hsub : G.mrca i j ⊆ G.branch s
      · exact Or.inr ⟨hsub, hs⟩
      · rcases G.nested (G.branch_mem s) (G.mrca_mem_clusters i j) hi (G.left_mem_mrca i j)
          with h' | h'
        · exact Or.inl ⟨hi, (ssubset_iff_subset_ne).mpr ⟨h', fun he => hsub (he ▸ subset_rfl)⟩⟩
        · exact absurd h' hsub
    · rintro (⟨hi, hs⟩ | ⟨h1, h2⟩)
      · exact ⟨hi, hs.trans h⟩
      · exact ⟨h1 (G.left_mem_mrca i j), h2⟩
  · rw [disjoint_filter]
    rintro s - ⟨-, hs⟩ ⟨h1, -⟩
    exact not_subset_of_ssubset hs h1

/-! ### Distances between clades -/

-- The mutations on the branches from `x` up to the clade `X`, the branch above `X` included.
private def tipCount (X : Finset (Fin n)) (x : Fin n) : ℕ :=
  #{s | x ∈ G.branch s ∧ G.branch s ⊆ X}

-- The mutations strictly above the clade `X` that the clade `Y` does not carry.
private def gapCount (X Y : Finset (Fin n)) : ℕ :=
  #{s | X ⊂ G.branch s ∧ Disjoint (G.branch s) Y}

-- Between two disjoint clusters, `d(x, y)` splits into a part that depends on `x` only and a
-- part that depends on the two clusters only.
private theorem distance_eq_tip_add_gap {X Y : Finset (Fin n)} (hX : X ∈ G.clusters)
    (hY : Y ∈ G.clusters) (hXY : Disjoint X Y) {x y : Fin n} (hx : x ∈ X) (hy : y ∈ Y) :
    G.distance x y = G.tipCount X x + G.gapCount X Y := by
  rw [distance_eq_card, tipCount, gapCount, ← card_union_of_disjoint]
  · congr 1
    ext s
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hxs, hys⟩
      by_cases hsub : G.branch s ⊆ X
      · exact Or.inl ⟨hxs, hsub⟩
      · right
        rcases G.nested (G.branch_mem s) hX hxs hx with h | h
        · exact absurd h hsub
        refine ⟨(ssubset_iff_subset_ne).mpr ⟨h, fun he => hsub (he ▸ subset_rfl)⟩, ?_⟩
        rcases G.laminar (G.branch_mem s) hY with h' | h' | h'
        · obtain ⟨z, hz⟩ := G.nonempty_of_mem_clusters hX
          exact absurd (h' (h hz)) (disjoint_left.mp hXY hz)
        · exact absurd (h' hy) hys
        · exact h'
    · rintro (⟨hxs, hsub⟩ | ⟨hss, hdis⟩)
      · exact ⟨hxs, fun hys => disjoint_left.mp hXY (hsub hys) hy⟩
      · exact ⟨hss.1 hx, fun hys => disjoint_left.mp hdis hys hy⟩
  · rw [disjoint_filter]
    rintro s - ⟨-, hsub⟩ ⟨hss, -⟩
    exact not_subset_of_ssubset hss hsub

-- The average distance between two disjoint clusters.
private theorem avgDist_eq {X Y : Finset (Fin n)} (hX : X ∈ G.clusters) (hY : Y ∈ G.clusters)
    (hXY : Disjoint X Y) :
    avgDist (fun i j => (G.distance i j : ℝ)) X Y =
      (∑ x ∈ X, (G.tipCount X x : ℝ)) / #X + G.gapCount X Y := by
  have hXn : (#X : ℝ) ≠ 0 := by
    have := (G.nonempty_of_mem_clusters hX).card_pos
    positivity
  have hYn : (#Y : ℝ) ≠ 0 := by
    have := (G.nonempty_of_mem_clusters hY).card_pos
    positivity
  have h : ∀ x ∈ X, ∀ y ∈ Y,
      (G.distance x y : ℝ) = (G.tipCount X x : ℝ) + (G.gapCount X Y : ℝ) := fun x hx y hy => by
    rw [G.distance_eq_tip_add_gap hX hY hXY hx hy]
    push_cast
    rfl
  simp only [avgDist]
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => h x hx y hy]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [← mul_sum]
  field_simp

-- Siblings: no mutation lies strictly above `A` and outside `B`.
private theorem gapCount_eq_zero {A B : Finset (Fin n)} (hA : A ∈ G.clusters)
    (hB : B ∈ G.clusters) (hU : A ∪ B ∈ G.clusters) : G.gapCount A B = 0 := by
  rw [gapCount, card_eq_zero, filter_eq_empty_iff]
  rintro s - ⟨hss, hdis⟩
  obtain ⟨a, ha⟩ := G.nonempty_of_mem_clusters hA
  obtain ⟨b, hb⟩ := G.nonempty_of_mem_clusters hB
  rcases G.nested (G.branch_mem s) hU (hss.1 ha) (mem_union_left _ ha) with h | h
  · obtain ⟨y, hy, hyA⟩ := exists_of_ssubset hss
    rcases mem_union.mp (h hy) with h' | h'
    · exact hyA h'
    · exact disjoint_left.mp hdis hy h'
  · exact disjoint_left.mp hdis (h (mem_union_right _ hb)) hb

-- A mutation on the branch above `A ∪ B` lies strictly above `A` and outside a clade `C`
-- disjoint from `A ∪ B`.
private theorem gapCount_pos {A B C : Finset (Fin n)} (hB : B.Nonempty) (hAB : Disjoint A B)
    (hC : Disjoint (A ∪ B) C) {s : Fin L} (hs : G.branch s = A ∪ B) : 0 < G.gapCount A C := by
  rw [gapCount, card_pos]
  obtain ⟨b, hb⟩ := hB
  refine ⟨s, mem_filter.mpr ⟨mem_univ _, ?_, hs ▸ hC⟩⟩
  rw [hs]
  exact (ssubset_iff_of_subset subset_union_left).mpr
    ⟨b, mem_union_right _ hb, disjoint_right.mp hAB hb⟩

-- If a clade `C` lies in a cluster `M₁` strictly above `A` and disjoint from `B`, then fewer
-- mutations separate `A` from `C` than from `B`.
private theorem gapCount_le {A B C M₁ : Finset (Fin n)} (hA : A ∈ G.clusters)
    (hM₁ : M₁ ∈ G.clusters) (hAM : A ⊂ M₁) (hMB : Disjoint M₁ B) (hC : C.Nonempty)
    (hCM : C ⊆ M₁) :
    G.gapCount A C ≤ G.gapCount A B ∧
      ((∃ s, G.branch s = M₁) → G.gapCount A C < G.gapCount A B) := by
  obtain ⟨a, ha⟩ := G.nonempty_of_mem_clusters hA
  obtain ⟨c, hc⟩ := hC
  have hsub : (univ.filter fun s => A ⊂ G.branch s ∧ Disjoint (G.branch s) C) ⊆
      univ.filter fun s => A ⊂ G.branch s ∧ Disjoint (G.branch s) B := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    refine ⟨hs.1, ?_⟩
    rcases G.nested (G.branch_mem s) hM₁ (hs.1.1 ha) (hAM.1 ha) with h | h
    · exact disjoint_of_subset_left h hMB
    · exact absurd (h (hCM hc)) (disjoint_left.mp hs.2.symm hc)
  refine ⟨card_le_card hsub, ?_⟩
  rintro ⟨s₀, hs₀⟩
  refine card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨s₀, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨hs₀ ▸ hAM, hs₀ ▸ hMB⟩
  · simp only [mem_filter, mem_univ, true_and, not_and]
    intro _ hdis
    exact disjoint_left.mp hdis (hs₀ ▸ hCM hc) hc

/-! ### Partitions into clusters -/

-- The current clades partition the haplotypes into clusters of `G`.
private def IsClusterPartition (P : Finset (Finset (Fin n))) : Prop :=
  P ⊆ G.clusters ∧ (∀ x, ∃ Z ∈ P, x ∈ Z) ∧ ∀ Z ∈ P, ∀ Z' ∈ P, Z ≠ Z' → Disjoint Z Z'

-- A cluster strictly above a clade of a partition into clusters contains another clade.
private theorem exists_clade_subset {P : Finset (Finset (Fin n))} (hP : G.IsClusterPartition P)
    {A M : Finset (Fin n)} (hA : A ∈ P) (hM : M ∈ G.clusters) (hAM : A ⊂ M) :
    ∃ C ∈ P, C ≠ A ∧ C ⊆ M ∧ ∃ c ∈ C, c ∈ M ∧ c ∉ A := by
  obtain ⟨c, hcM, hcA⟩ := exists_of_ssubset hAM
  obtain ⟨C, hC, hcC⟩ := hP.2.1 c
  have hCA : C ≠ A := fun h => hcA (h ▸ hcC)
  refine ⟨C, hC, hCA, ?_, c, hcC, hcM, hcA⟩
  rcases G.nested (hP.1 hC) hM hcC hcM with h | h
  · exact h
  · obtain ⟨a, ha⟩ := G.nonempty_of_mem_clusters (hP.1 hA)
    exact absurd (h (hAM.1 ha)) (disjoint_left.mp (hP.2.2 A hA C hC hCA.symm) ha)

-- Two distinct clades of a partition into clusters that are not siblings: a third clade is
-- at most as far from one of them as the other one, strictly so when every branch carries a
-- mutation.
private theorem exists_closer {P : Finset (Finset (Fin n))} (hP : G.IsClusterPartition P)
    {A B : Finset (Fin n)} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) (hU : A ∪ B ∉ G.clusters) :
    ∃ C ∈ P, C ≠ A ∧ C ≠ B ∧
      ((G.gapCount A C ≤ G.gapCount A B ∧
          (G.EveryBranchMutated → G.gapCount A C < G.gapCount A B)) ∨
        (G.gapCount B C ≤ G.gapCount B A ∧
          (G.EveryBranchMutated → G.gapCount B C < G.gapCount B A))) := by
  have hAc := hP.1 hA
  have hBc := hP.1 hB
  have hdAB := hP.2.2 A hA B hB hAB
  obtain ⟨a, ha⟩ := G.nonempty_of_mem_clusters hAc
  obtain ⟨b, hb⟩ := G.nonempty_of_mem_clusters hBc
  set M := G.mrca a b with hMdef
  have hMc : M ∈ G.clusters := G.mrca_mem_clusters a b
  have hab : a ≠ b := fun h => disjoint_left.mp hdAB ha (h ▸ hb)
  have hcard : 1 < #M := one_lt_card.mpr ⟨a, G.left_mem_mrca a b, b, G.right_mem_mrca a b, hab⟩
  -- one side of the split of `M` contains `a`, the other `b`
  have key : ∀ M₁ ∈ G.clusters, ∀ M₂ ∈ G.clusters, Disjoint M₁ M₂ → M₁ ∪ M₂ = M → a ∈ M₁ →
      ∃ C ∈ P, C ≠ A ∧ C ≠ B ∧
        ((G.gapCount A C ≤ G.gapCount A B ∧
            (G.EveryBranchMutated → G.gapCount A C < G.gapCount A B)) ∨
          (G.gapCount B C ≤ G.gapCount B A ∧
            (G.EveryBranchMutated → G.gapCount B C < G.gapCount B A))) := by
    intro M₁ hM₁ M₂ hM₂ hd hMU haM₁
    obtain ⟨m₂, hm₂⟩ := G.nonempty_of_mem_clusters hM₂
    have hbM₁ : b ∉ M₁ := by
      intro hbM₁
      have := G.mrca_subset hM₁ haM₁ hbM₁
      rw [← hMdef, ← hMU] at this
      exact disjoint_left.mp hd (this (mem_union_right _ hm₂)) hm₂
    have hbM₂ : b ∈ M₂ := by
      have := G.right_mem_mrca a b
      rw [← hMdef, ← hMU] at this
      rcases mem_union.mp this with h | h
      · exact absurd h hbM₁
      · exact h
    have haM₂ : a ∉ M₂ := disjoint_left.mp hd haM₁
    -- `A` lies in `M₁` and `B` in `M₂`
    have hAM : A ⊆ M := by
      rcases G.nested hAc hMc ha (G.left_mem_mrca a b) with h | h
      · exact h
      · exact absurd (h (G.right_mem_mrca a b)) (disjoint_right.mp hdAB hb)
    have hBM : B ⊆ M := by
      rcases G.nested hBc hMc hb (G.right_mem_mrca a b) with h | h
      · exact h
      · exact absurd (h (G.left_mem_mrca a b)) (disjoint_left.mp hdAB ha)
    have hAM₂ : Disjoint A M₂ := by
      rcases G.laminar hAc hM₂ with h | h | h
      · exact absurd (h ha) haM₂
      · exact absurd (h hbM₂) (disjoint_right.mp hdAB hb)
      · exact h
    have hBM₁ : Disjoint B M₁ := by
      rcases G.laminar hBc hM₁ with h | h | h
      · exact absurd (h hb) hbM₁
      · exact absurd (h haM₁) (disjoint_left.mp hdAB ha)
      · exact h
    have hAM₁ : A ⊆ M₁ := fun x hx => by
      have := hAM hx
      rw [← hMU] at this
      rcases mem_union.mp this with h | h
      · exact h
      · exact absurd h (disjoint_left.mp hAM₂ hx)
    have hBM₂ : B ⊆ M₂ := fun x hx => by
      have := hBM hx
      rw [← hMU] at this
      rcases mem_union.mp this with h | h
      · exact absurd h (disjoint_left.mp hBM₁ hx)
      · exact h
    have hM₁univ : M₁ ≠ univ := fun h => hbM₁ (h ▸ mem_univ b)
    have hM₂univ : M₂ ≠ univ := fun h => haM₂ (h ▸ mem_univ a)
    by_cases hA₁ : A = M₁
    · -- then `B ⊂ M₂`
      have hB₂ : B ⊂ M₂ := (ssubset_iff_subset_ne).mpr ⟨hBM₂, fun h => hU (by
        rw [hA₁, h, hMU]; exact hMc)⟩
      obtain ⟨C, hC, hCB, hCM, -⟩ := G.exists_clade_subset hP hB hM₂ hB₂
      have hCA : C ≠ A := fun h => by
        obtain ⟨c, hc⟩ := G.nonempty_of_mem_clusters (hP.1 hC)
        exact disjoint_left.mp hAM₂ (h ▸ hc) (hCM hc)
      have := G.gapCount_le hBc hM₂ hB₂ (disjoint_of_subset_right hAM₁ hd.symm)
        (G.nonempty_of_mem_clusters (hP.1 hC)) hCM
      exact ⟨C, hC, hCA, hCB, Or.inr ⟨this.1, fun hE => this.2 (hE M₂ hM₂ hM₂univ)⟩⟩
    · have hA₁' : A ⊂ M₁ := (ssubset_iff_subset_ne).mpr ⟨hAM₁, hA₁⟩
      obtain ⟨C, hC, hCA, hCM, -⟩ := G.exists_clade_subset hP hA hM₁ hA₁'
      have hCB : C ≠ B := fun h => by
        obtain ⟨c, hc⟩ := G.nonempty_of_mem_clusters (hP.1 hC)
        exact disjoint_left.mp hBM₁ (h ▸ hc) (hCM hc)
      have := G.gapCount_le hAc hM₁ hA₁' (disjoint_of_subset_right hBM₂ hd)
        (G.nonempty_of_mem_clusters (hP.1 hC)) hCM
      exact ⟨C, hC, hCA, hCB, Or.inl ⟨this.1, fun hE => this.2 (hE M₁ hM₁ hM₁univ)⟩⟩
  obtain ⟨M₁, hM₁, M₂, hM₂, hd, hMU⟩ := G.exists_split hMc hcard
  have haM : a ∈ M := G.left_mem_mrca a b
  rw [← hMU] at haM
  rcases mem_union.mp haM with h | h
  · exact key M₁ hM₁ M₂ hM₂ hd hMU h
  · exact key M₂ hM₂ M₁ hM₁ hd.symm (by rw [union_comm]; exact hMU) h

-- A partition into at least two clusters has two clades that are siblings.
private theorem exists_siblings {P : Finset (Finset (Fin n))} (hP : G.IsClusterPartition P)
    (h2 : 2 ≤ #P) : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ A ∪ B ∈ G.clusters := by
  classical
  obtain ⟨hsub, hcov, hdisj⟩ := hP
  set S := G.clusters.filter fun C => ∃ X ∈ P, ∃ Y ∈ P, X ≠ Y ∧ X ⊆ C ∧ Y ⊆ C with hSdef
  have hS : S.Nonempty := by
    obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.mp h2
    exact ⟨univ, mem_filter.mpr
      ⟨G.univ_mem_clusters, X, hX, Y, hY, hXY, subset_univ _, subset_univ _⟩⟩
  obtain ⟨C, hCS, hmin⟩ := S.exists_min_image card hS
  obtain ⟨hC, X, hX, Y, hY, hXY, hXC, hYC⟩ := mem_filter.mp hCS
  -- a current clade inside which a cluster containing two current clades lies is impossible
  have notInside : ∀ Z ∈ P, ¬ C ⊆ Z := by
    intro Z hZ h
    by_cases hXZ : X = Z
    · obtain ⟨y, hy⟩ := G.nonempty_of_mem_clusters (hsub hY)
      have hYZ : Y ≠ Z := fun h' => hXY (hXZ.trans h'.symm)
      exact disjoint_left.mp (hdisj Y hY Z hZ hYZ) hy (h (hYC hy))
    · obtain ⟨x, hx⟩ := G.nonempty_of_mem_clusters (hsub hX)
      exact disjoint_left.mp (hdisj X hX Z hZ hXZ) hx (h (hXC hx))
  -- current clades meeting `C` lie inside `C`
  have inside : ∀ Z ∈ P, ∀ z ∈ Z, z ∈ C → Z ⊆ C := by
    intro Z hZ z hz hzC
    rcases G.nested (hsub hZ) hC hz hzC with h | h
    · exact h
    · exact absurd h (notInside Z hZ)
  have hCcard : 1 < #C := by
    obtain ⟨x, hx⟩ := G.nonempty_of_mem_clusters (hsub hX)
    obtain ⟨y, hy⟩ := G.nonempty_of_mem_clusters (hsub hY)
    have hxy : x ≠ y := fun e => disjoint_left.mp (hdisj X hX Y hY hXY) hx (e ▸ hy)
    exact one_lt_card.mpr ⟨x, hXC hx, y, hYC hy, hxy⟩
  obtain ⟨D₁, hD₁, D₂, hD₂, hD, hDC⟩ := G.exists_split hC hCcard
  -- each part of the split lies in one current clade
  have part : ∀ D ∈ G.clusters, D ⊆ C → D ≠ C → ∃ Z ∈ P, D ⊆ Z ∧ Z ⊆ C := by
    intro D hDc hDsub hDne
    obtain ⟨d, hd⟩ := G.nonempty_of_mem_clusters hDc
    obtain ⟨Z, hZ, hdZ⟩ := hcov d
    refine ⟨Z, hZ, ?_, inside Z hZ d hdZ (hDsub hd)⟩
    rcases G.nested hDc (hsub hZ) hd hdZ with h | h
    · exact h
    · by_contra hDZ
      obtain ⟨e, he, heZ⟩ := not_subset.mp hDZ
      obtain ⟨Z', hZ', heZ'⟩ := hcov e
      have hZZ' : Z ≠ Z' := fun h' => heZ (h' ▸ heZ')
      have hZ'D : Z' ⊆ D := by
        rcases G.nested (hsub hZ') hDc heZ' he with h'' | h''
        · exact h''
        · obtain ⟨z, hz⟩ := G.nonempty_of_mem_clusters (hsub hZ)
          exact absurd (h'' (h hz)) (disjoint_left.mp (hdisj Z hZ Z' hZ' hZZ') hz)
      have hDS : D ∈ S := mem_filter.mpr ⟨hDc, Z, hZ, Z', hZ', hZZ', h, hZ'D⟩
      have h1 := hmin D hDS
      have h2 := card_lt_card ((ssubset_iff_subset_ne).mpr ⟨hDsub, hDne⟩)
      omega
  have hD₁C : D₁ ⊆ C := hDC ▸ subset_union_left
  have hD₂C : D₂ ⊆ C := hDC ▸ subset_union_right
  have hD₁ne : D₁ ≠ C := by
    intro h
    obtain ⟨y, hy⟩ := G.nonempty_of_mem_clusters hD₂
    exact disjoint_left.mp hD (h ▸ hD₂C hy) hy
  have hD₂ne : D₂ ≠ C := by
    intro h
    obtain ⟨y, hy⟩ := G.nonempty_of_mem_clusters hD₁
    exact disjoint_right.mp hD (h ▸ hD₁C hy) hy
  obtain ⟨Z₁, hZ₁, hDZ₁, hZ₁C⟩ := part D₁ hD₁ hD₁C hD₁ne
  obtain ⟨Z₂, hZ₂, hDZ₂, hZ₂C⟩ := part D₂ hD₂ hD₂C hD₂ne
  have hunion : Z₁ ∪ Z₂ = C :=
    Subset.antisymm (union_subset hZ₁C hZ₂C) (hDC ▸ union_subset_union hDZ₁ hDZ₂)
  have hZne : Z₁ ≠ Z₂ := by
    rintro rfl
    rw [union_self] at hunion
    exact notInside Z₁ hZ₁ hunion.ge
  exact ⟨Z₁, hZ₁, Z₂, hZ₂, hZne, hunion ▸ hC⟩

/-! ### The tree builder on a genealogy -/

-- On a partition into clusters, mutual nearest clades are siblings.
private theorem union_mem_of_isMutualNearest {P : Finset (Finset (Fin n))}
    (hP : G.IsClusterPartition P) {A B : Finset (Fin n)}
    (h : IsMutualNearest (fun i j => (G.distance i j : ℝ)) P A B) : A ∪ B ∈ G.clusters := by
  obtain ⟨hA, hB, hAB, hnear⟩ := h
  by_contra hU
  obtain ⟨C, hC, hCA, hCB, hcl⟩ := G.exists_closer hP hA hB hAB hU
  obtain ⟨a, ha⟩ := G.nonempty_of_mem_clusters (hP.1 hA)
  obtain ⟨b, hb⟩ := G.nonempty_of_mem_clusters (hP.1 hB)
  obtain ⟨c, hc⟩ := G.nonempty_of_mem_clusters (hP.1 hC)
  obtain ⟨h1, h2⟩ := hnear C hC hCA hCB c hc
  have hdAB := hP.2.2 A hA B hB hAB
  have hdAC := hP.2.2 A hA C hC hCA.symm
  have hdBC := hP.2.2 B hB C hC hCB.symm
  rcases hcl with ⟨hle, -⟩ | ⟨hle, -⟩
  · have hlt : (G.distance a b : ℝ) < G.distance a c := h1 a ha b hb
    rw [G.distance_eq_tip_add_gap (hP.1 hA) (hP.1 hB) hdAB ha hb,
      G.distance_eq_tip_add_gap (hP.1 hA) (hP.1 hC) hdAC ha hc] at hlt
    have : G.tipCount A a + G.gapCount A B < G.tipCount A a + G.gapCount A C := by
      exact_mod_cast hlt
    omega
  · have hlt : (G.distance b a : ℝ) < G.distance b c := h2 b hb a ha
    rw [G.distance_eq_tip_add_gap (hP.1 hB) (hP.1 hA) hdAB.symm hb ha,
      G.distance_eq_tip_add_gap (hP.1 hB) (hP.1 hC) hdBC hb hc] at hlt
    have : G.tipCount B b + G.gapCount B A < G.tipCount B b + G.gapCount B C := by
      exact_mod_cast hlt
    omega

-- On a partition into clusters, with a mutation on every branch, sibling clades are mutual
-- nearest.
private theorem isMutualNearest_of_union_mem {P : Finset (Finset (Fin n))}
    (hP : G.IsClusterPartition P) (hE : G.EveryBranchMutated) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) (hU : A ∪ B ∈ G.clusters) :
    IsMutualNearest (fun i j => (G.distance i j : ℝ)) P A B := by
  refine ⟨hA, hB, hAB, fun C hC hCA hCB c hc => ?_⟩
  have hAc := hP.1 hA
  have hBc := hP.1 hB
  have hCc := hP.1 hC
  have hdAB := hP.2.2 A hA B hB hAB
  have hdAC := hP.2.2 A hA C hC hCA.symm
  have hdBC := hP.2.2 B hB C hC hCB.symm
  have hdUC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hdAC, hdBC⟩
  have hUuniv : A ∪ B ≠ univ := fun h => by
    have := disjoint_left.mp hdUC (h ▸ mem_univ c)
    exact this hc
  obtain ⟨s, hs⟩ := hE _ hU hUuniv
  have hgAB := G.gapCount_eq_zero hAc hBc hU
  have hgBA := G.gapCount_eq_zero hBc hAc (by rw [union_comm]; exact hU)
  have hgAC := G.gapCount_pos (G.nonempty_of_mem_clusters hBc) hdAB hdUC hs
  have hgBC := G.gapCount_pos (G.nonempty_of_mem_clusters hAc) hdAB.symm
    (by rw [union_comm]; exact hdUC) (by rw [union_comm]; exact hs)
  refine ⟨fun a ha b hb => ?_, fun b hb a ha => ?_⟩
  · change (G.distance a b : ℝ) < G.distance a c
    rw [G.distance_eq_tip_add_gap hAc hBc hdAB ha hb, G.distance_eq_tip_add_gap hAc hCc hdAC ha hc,
      hgAB]
    exact_mod_cast Nat.add_lt_add_left hgAC _
  · change (G.distance b a : ℝ) < G.distance b c
    rw [G.distance_eq_tip_add_gap hBc hAc hdAB.symm hb ha,
      G.distance_eq_tip_add_gap hBc hCc hdBC hb hc, hgBA]
    exact_mod_cast Nat.add_lt_add_left hgBC _

-- On a partition into clusters, sibling clades satisfy the criterion of Speidel et al.
private theorem isMutualNearestAvg_of_union_mem {P : Finset (Finset (Fin n))}
    (hP : G.IsClusterPartition P) {A B : Finset (Fin n)} (hA : A ∈ P) (hB : B ∈ P)
    (hAB : A ≠ B) (hU : A ∪ B ∈ G.clusters) :
    IsMutualNearestAvg (fun i j => (G.distance i j : ℝ)) P A B := by
  have hAc := hP.1 hA
  have hBc := hP.1 hB
  have hdAB := hP.2.2 A hA B hB hAB
  refine ⟨hA, hB, hAB, fun C hC hCA => ?_, fun C hC hCB => ?_⟩
  · by_cases hCB : C = B
    · rw [hCB]
    · rw [G.avgDist_eq hAc hBc hdAB, G.avgDist_eq hAc (hP.1 hC) (hP.2.2 A hA C hC (Ne.symm hCA)),
        G.gapCount_eq_zero hAc hBc hU]
      simp
  · by_cases hCA : C = A
    · rw [hCA]
    · rw [G.avgDist_eq hBc hAc hdAB.symm,
        G.avgDist_eq hBc (hP.1 hC) (hP.2.2 B hB C hC (Ne.symm hCB)),
        G.gapCount_eq_zero hBc hAc (by rw [union_comm]; exact hU)]
      simp

-- On a partition into clusters, with a mutation on every branch, the criterion of Speidel et al.
-- holds only for siblings.
private theorem union_mem_of_isMutualNearestAvg {P : Finset (Finset (Fin n))}
    (hP : G.IsClusterPartition P) (hE : G.EveryBranchMutated) {A B : Finset (Fin n)}
    (h : IsMutualNearestAvg (fun i j => (G.distance i j : ℝ)) P A B) : A ∪ B ∈ G.clusters := by
  obtain ⟨hA, hB, hAB, hnA, hnB⟩ := h
  by_contra hU
  obtain ⟨C, hC, hCA, hCB, hcl⟩ := G.exists_closer hP hA hB hAB hU
  have hAc := hP.1 hA
  have hBc := hP.1 hB
  have hCc := hP.1 hC
  have hdAB := hP.2.2 A hA B hB hAB
  rcases hcl with ⟨-, hlt⟩ | ⟨-, hlt⟩
  · have := hnA C hC hCA
    rw [G.avgDist_eq hAc hBc hdAB, G.avgDist_eq hAc hCc (hP.2.2 A hA C hC (Ne.symm hCA))] at this
    have h' : (G.gapCount A C : ℝ) < G.gapCount A B := by exact_mod_cast hlt hE
    linarith
  · have := hnB C hC hCB
    rw [G.avgDist_eq hBc hAc hdAB.symm,
      G.avgDist_eq hBc hCc (hP.2.2 B hB C hC (Ne.symm hCB))] at this
    have h' : (G.gapCount B C : ℝ) < G.gapCount B A := by exact_mod_cast hlt hE
    linarith

-- The invariant of the tree builder on the distances of `G`: the current clades partition the
-- haplotypes into clusters, and the clades formed so far are the clusters inside current clades.
private def Inv (σ : Finset (Finset (Fin n)) × Finset (Finset (Fin n))) : Prop :=
  G.IsClusterPartition σ.1 ∧ σ.2 = G.clusters.filter fun X => ∃ Z ∈ σ.1, X ⊆ Z

private theorem inv_init : G.Inv (univ.image ({·}), univ.image ({·})) := by
  refine ⟨⟨?_, fun x => ⟨{x}, mem_image_of_mem _ (mem_univ x), mem_singleton_self x⟩, ?_⟩, ?_⟩
  · intro Z hZ
    obtain ⟨x, -, rfl⟩ := mem_image.mp hZ
    exact G.singleton_mem_clusters x
  · intro Z hZ Z' hZ' hne
    obtain ⟨x, -, rfl⟩ := mem_image.mp hZ
    obtain ⟨y, -, rfl⟩ := mem_image.mp hZ'
    rw [disjoint_singleton]
    rintro rfl
    exact hne rfl
  · ext X
    simp only [mem_image, mem_univ, true_and, mem_filter, exists_exists_eq_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨G.singleton_mem_clusters x, x, subset_rfl⟩
    · rintro ⟨hX, x, hXx⟩
      exact ⟨x, ((G.nonempty_of_mem_clusters hX).subset_singleton_iff.mp hXx).symm⟩

private theorem card_merge {P : Finset (Finset (Fin n))} (hP : G.IsClusterPartition P)
    {A B : Finset (Fin n)} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    #(insert (A ∪ B) ((P.erase A).erase B)) + 1 = #P := by
  have hnot : A ∪ B ∉ (P.erase A).erase B := by
    intro h
    rw [mem_erase, mem_erase] at h
    obtain ⟨hUB, hUA, hUP⟩ := h
    obtain ⟨a, ha⟩ := G.nonempty_of_mem_clusters (hP.1 hA)
    exact disjoint_left.mp (hP.2.2 _ hUP A hA hUA) (mem_union_left _ ha) ha
  rw [card_insert_of_notMem hnot, card_erase_of_mem (mem_erase.mpr ⟨hAB.symm, hB⟩),
    card_erase_of_mem hA]
  have := one_lt_card.mpr ⟨A, hA, B, hB, hAB⟩
  omega

private theorem inv_step {σ σ' : Finset (Finset (Fin n)) × Finset (Finset (Fin n))}
    (h : G.Inv σ) (hs : BuilderStep (fun i j => (G.distance i j : ℝ)) σ σ') : G.Inv σ' := by
  cases hs with
  | @merge P F A B hAB' =>
  obtain ⟨hP, hF⟩ := h
  simp only at hP hF
  have hU := G.union_mem_of_isMutualNearest hP hAB'
  obtain ⟨hA, hB, hAB, -⟩ := hAB'
  have hdAB := hP.2.2 A hA B hB hAB
  have hmem : ∀ {Z}, Z ∈ (P.erase A).erase B → Z ∈ P ∧ Z ≠ A ∧ Z ≠ B := fun hZ => by
    rw [mem_erase, mem_erase] at hZ
    exact ⟨hZ.2.2, hZ.2.1, hZ.1⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro Z hZ
    rcases mem_insert.mp hZ with rfl | hZ
    · exact hU
    · exact hP.1 (hmem hZ).1
  · intro x
    obtain ⟨Z, hZ, hxZ⟩ := hP.2.1 x
    by_cases hZA : Z = A
    · exact ⟨A ∪ B, mem_insert_self _ _, mem_union_left _ (hZA ▸ hxZ)⟩
    by_cases hZB : Z = B
    · exact ⟨A ∪ B, mem_insert_self _ _, mem_union_right _ (hZB ▸ hxZ)⟩
    exact ⟨Z, mem_insert_of_mem (mem_erase.mpr ⟨hZB, mem_erase.mpr ⟨hZA, hZ⟩⟩), hxZ⟩
  · have hUZ : ∀ Z ∈ (P.erase A).erase B, Disjoint (A ∪ B) Z := fun Z hZ => by
      obtain ⟨hZ, hZA, hZB⟩ := hmem hZ
      exact disjoint_union_left.mpr ⟨hP.2.2 A hA Z hZ (Ne.symm hZA), hP.2.2 B hB Z hZ (Ne.symm hZB)⟩
    intro Z hZ Z' hZ' hne
    rcases mem_insert.mp hZ with rfl | hZ <;> rcases mem_insert.mp hZ' with rfl | hZ'
    · exact absurd rfl hne
    · exact hUZ Z' hZ'
    · exact (hUZ Z hZ).symm
    · exact hP.2.2 Z (hmem hZ).1 Z' (hmem hZ').1 hne
  · change insert (A ∪ B) F =
      G.clusters.filter fun X => ∃ Z ∈ insert (A ∪ B) ((P.erase A).erase B), X ⊆ Z
    rw [hF]
    ext X
    simp only [mem_insert, mem_filter]
    constructor
    · rintro (rfl | ⟨hX, Z, hZ, hXZ⟩)
      · exact ⟨hU, A ∪ B, Or.inl rfl, subset_rfl⟩
      · refine ⟨hX, ?_⟩
        by_cases hZA : Z = A
        · exact ⟨A ∪ B, Or.inl rfl, hXZ.trans (hZA ▸ subset_union_left)⟩
        by_cases hZB : Z = B
        · exact ⟨A ∪ B, Or.inl rfl, hXZ.trans (hZB ▸ subset_union_right)⟩
        exact ⟨Z, Or.inr (mem_erase.mpr ⟨hZB, mem_erase.mpr ⟨hZA, hZ⟩⟩), hXZ⟩
    · rintro ⟨hX, Z, hZ, hXZ⟩
      rcases hZ with rfl | hZ
      · -- a cluster inside `A ∪ B` is `A ∪ B` or lies in `A` or in `B`
        rcases G.laminar hX (hP.1 hA) with h | h | h
        · exact Or.inr ⟨hX, A, hA, h⟩
        · rcases G.laminar hX (hP.1 hB) with h' | h' | h'
          · obtain ⟨a, ha⟩ := G.nonempty_of_mem_clusters (hP.1 hA)
            exact absurd (h' (h ha)) (disjoint_left.mp hdAB ha)
          · exact Or.inl (Subset.antisymm hXZ (union_subset h h'))
          · refine Or.inr ⟨hX, A, hA, fun x hx => ?_⟩
            rcases mem_union.mp (hXZ hx) with h'' | h''
            · exact h''
            · exact absurd h'' (disjoint_left.mp h' hx)
        · refine Or.inr ⟨hX, B, hB, fun x hx => ?_⟩
          rcases mem_union.mp (hXZ hx) with h'' | h''
          · exact absurd h'' (disjoint_left.mp h hx)
          · exact h''
      · exact Or.inr ⟨hX, Z, (hmem hZ).1, hXZ⟩

private theorem inv_of_reflTransGen {σ : Finset (Finset (Fin n)) × Finset (Finset (Fin n))}
    (h : Relation.ReflTransGen (BuilderStep fun i j => (G.distance i j : ℝ))
      (univ.image ({·}), univ.image ({·})) σ) : G.Inv σ := by
  induction h with
  | refl => exact G.inv_init
  | tail _ hs ih => exact G.inv_step ih hs

end MutatedGenealogy

/-! ### Clade-size-weighted averages -/

-- Replacing the rows of two disjoint clades by their clade-size-weighted average gives the
-- average distances from their union.
theorem avgDist_union_left {X : Type} [DecidableEq X] (d : X → X → ℝ)
    {A B : Finset X} (C : Finset X) (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) :
    avgDist d (A ∪ B) C = (#A * avgDist d A C + #B * avgDist d B C) / (#A + #B) := by
  have hA' : (#A : ℝ) ≠ 0 := by have := hA.card_pos; positivity
  have hB' : (#B : ℝ) ≠ 0 := by have := hB.card_pos; positivity
  have hC' : (#C : ℝ) ≠ 0 := by have := hC.card_pos; positivity
  unfold avgDist
  rw [sum_union hAB, card_union_of_disjoint hAB]
  push_cast
  field_simp

-- Replacing the columns of two disjoint clades by their clade-size-weighted average gives the
-- average distances to their union.
theorem avgDist_union_right {X : Type} [DecidableEq X] (d : X → X → ℝ)
    {A B : Finset X} (C : Finset X) (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) :
    avgDist d C (A ∪ B) = (#A * avgDist d C A + #B * avgDist d C B) / (#A + #B) := by
  have hA' : (#A : ℝ) ≠ 0 := by have := hA.card_pos; positivity
  have hB' : (#B : ℝ) ≠ 0 := by have := hB.card_pos; positivity
  have hC' : (#C : ℝ) ≠ 0 := by have := hC.card_pos; positivity
  unfold avgDist
  simp_rw [sum_union hAB]
  rw [sum_add_distrib, card_union_of_disjoint hAB]
  push_cast
  field_simp

/-! ### The Li–Stephens distance without recombination -/

-- A path whose consecutive values agree is constant.
private theorem forall_castSucc_eq_succ_iff {T K : ℕ} (z : Fin (T + 1) → Fin K) :
    (∀ t : Fin T, z t.castSucc = z t.succ) ↔ ∀ t, z t = z 0 := by
  constructor
  · intro h t
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih => rw [← h t, ih]
  · intro h t
    rw [h t.castSucc, h t.succ]

-- Without switching, only the constant copying path has positive weight.
private theorem copyingWeight_zero {K T : ℕ} (p : ℝ) (x : ℕ → Bool) (H : Fin K → ℕ → Bool)
    (ℓ : Fin (T + 1)) (k : Fin K) :
    ∑ z : Fin (T + 1) → Fin K with z ℓ = k, pathProb (derivedHmm K 0 p) (LiStephens.obs H x) T z =
      1 / K * ∏ t : Fin (T + 1), (if x t = true ∧ H k t = false then p else 1 - p) := by
  have hmem : (fun _ : Fin (T + 1) => k) ∈ (univ.filter fun z : Fin (T + 1) → Fin K => z ℓ = k) :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [sum_eq_single_of_mem _ hmem]
  · rw [pathProb_eq_prod]
    simp [derivedHmm, LiStephens.hmm, LiStephens.trans, LiStephens.obs]
  · intro z hz hne
    rw [mem_filter] at hz
    have hcon : ∃ t : Fin T, z t.castSucc ≠ z t.succ := by
      by_contra hcon
      have hall : ∀ t : Fin T, z t.castSucc = z t.succ := fun t => by
        by_contra h
        exact hcon ⟨t, h⟩
      apply hne
      funext t
      rw [(forall_castSucc_eq_succ_iff z).mp hall t, ← (forall_castSucc_eq_succ_iff z).mp hall ℓ,
        hz.2]
    obtain ⟨t, ht⟩ := hcon
    rw [pathProb_eq_prod]
    have h0 : ∏ t : Fin T, (derivedHmm K 0 p).trans (z t.castSucc) (z t.succ) = 0 :=
      prod_eq_zero (mem_univ t) (by simp [derivedHmm, LiStephens.hmm, LiStephens.trans, ht])
    rw [h0, mul_zero, zero_mul]

-- The emission weights along the sites, without switching.
private theorem prod_emit {T : ℕ} (p : ℝ) (x y : Fin (T + 1) → Bool) :
    ∏ t, (if x t = true ∧ y t = false then p else 1 - p) =
      p ^ derivedDistance x y * (1 - p) ^ (T + 1 - derivedDistance x y) := by
  rw [prod_ite, prod_const, prod_const, derivedDistance]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (T + 1))))
    (fun t => x t = true ∧ y t = false)
  rw [card_univ, Fintype.card_fin] at this
  omega

-- The Li–Stephens distance at switch probability `0` is the derived-mutation distance.
theorem lsDistance_zero {K : ℕ} (T : ℕ) (x : ℕ → Bool) (H : Fin K → ℕ → Bool) (ℓ : Fin (T + 1))
    (k : Fin K) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    lsDistance T 0 p x H ℓ k = derivedDistance (fun t : Fin (T + 1) => x t) fun t => H k t := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have h1p : 0 < 1 - p := by linarith
  unfold lsDistance
  rw [copyingWeight_zero, prod_emit]
  set d := derivedDistance (fun t : Fin (T + 1) => x t) fun t => H k t
  have hd : d ≤ T + 1 := by
    have := card_filter_le (univ : Finset (Fin (T + 1)))
      (fun t => x t = true ∧ H k t = false)
    rw [card_univ, Fintype.card_fin] at this
    exact this
  rw [show (K : ℝ) * (1 / K * (p ^ d * (1 - p) ^ (T + 1 - d))) = p ^ d * (1 - p) ^ (T + 1 - d) by
    field_simp]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hp0.ne' h1p.ne', Nat.cast_sub hd]
  have hlog : Real.log p - Real.log (1 - p) ≠ 0 := by
    intro h
    have he : Real.log p = Real.log (1 - p) := by linarith
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hp0) (Set.mem_Ioi.mpr h1p) he
    exact hp (by linarith)
  field_simp
  push_cast
  ring

-- The joint copying weight is continuous in the switch probability.
private theorem continuous_copyingWeight {K T : ℕ} (p : ℝ) (x : ℕ → Bool) (H : Fin K → ℕ → Bool)
    (ℓ : Fin (T + 1)) (k : Fin K) :
    Continuous fun ρ : ℝ => ∑ z : Fin (T + 1) → Fin K with z ℓ = k,
      pathProb (derivedHmm K ρ p) (LiStephens.obs H x) T z := by
  refine continuous_finsetSum _ fun z _ => ?_
  simp only [pathProb_eq_prod, derivedHmm, LiStephens.hmm, LiStephens.trans]
  fun_prop

-- In the limit of no recombination, the Li–Stephens distance tends to the derived-mutation
-- distance.
theorem tendsto_lsDistance {K : ℕ} (T : ℕ) (x : ℕ → Bool) (H : Fin K → ℕ → Bool)
    (ℓ : Fin (T + 1)) (k : Fin K) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    Tendsto (fun ρ => lsDistance T ρ p x H ℓ k) (𝓝[>] 0)
      (𝓝 (derivedDistance (fun t : Fin (T + 1) => x t) fun t => H k t)) := by
  rw [← lsDistance_zero T x H ℓ k hp0 hp1 hp]
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have h1p : 0 < 1 - p := by linarith
  have hpos : (K : ℝ) * ∑ z : Fin (T + 1) → Fin K with z ℓ = k,
      pathProb (derivedHmm K 0 p) (LiStephens.obs H x) T z ≠ 0 := by
    rw [copyingWeight_zero, prod_emit]
    have : 0 < p ^ derivedDistance (fun t : Fin (T + 1) => x t) (fun t => H k t) *
        (1 - p) ^ (T + 1 - derivedDistance (fun t : Fin (T + 1) => x t) fun t => H k t) := by
      positivity
    field_simp
    exact this.ne'
  have hc : ContinuousAt (fun ρ => lsDistance T ρ p x H ℓ k) 0 := by
    unfold lsDistance
    exact (((continuous_const.mul (continuous_copyingWeight p x H ℓ k)).continuousAt.log
      hpos).sub continuousAt_const).div_const _
  exact hc.tendsto

/-! ### The main theorem -/

/-- **Derived-mutation distance and tree reconstruction** (Speidel, Forest, Shi and Myers, 2019,
Supplementary Note, Sections 1, 2.3 and 3.2). Let `G` be a rooted binary tree on the haplotypes
`Fin n` with one mutation on one branch at each of `L` sites, as under the infinite-sites model
without recombination, and let `d(i, j) = G.distance i j` be the number of sites derived in `i`
and ancestral in `j`.

1. `d(i, j)` is the number of mutations on the path from `i` up to the most recent common
   ancestor of `i` and `j`.
2. If `j` coalesces with `i` strictly before `j'` does, that is, if the vertex where the lineage
   of `j` joins that of `i` lies strictly below the vertex where the lineage of `j'` joins it
   (`G.mrca i j ⊂ G.mrca i j'`), then `d(i, j) ≤ d(i, j')`, with strict inequality when some
   mutation lies on the lineage of `i` between the two coalescence events (on a branch above a
   vertex `C` with `G.mrca i j ⊆ C ⊂ G.mrca i j'`).
3. Suppose that every branch carries at least one mutation, and run the agglomerative tree builder
   on `d` from the haplotypes as clades of their own, each step merging two mutual nearest current
   clades (`BuilderStep`). In every state `(P, F)` that it reaches, with current clades `P` and
   clades `F` formed so far: two distinct current clades are mutual nearest exactly when they are
   siblings in `G` (their union is a cluster of `G`), and exactly when they satisfy the criterion
   of Speidel et al. on the clade-size-weighted average distances (`IsMutualNearestAvg`); a mutual
   nearest pair exists while at least two clades remain; each step leaves one clade fewer; and a
   state from which no step is possible is the one whose only current clade holds all the
   haplotypes and whose clades formed are the clusters of `G`. So every run of the builder
   reconstructs the topology of `G` in `n - 1` steps.
4. For a target haplotype `x` and a panel `H` of `K` haplotypes on the sites `0, …, T`, and a
   mutation probability `0 < p < 1` with `p ≠ 1 / 2`, the position-specific distance from `x` to
   the haplotype `k` of the panel at the site `ℓ`, in the Li–Stephens model with
   ancestral/derived emissions and switch probability `ρ` (`lsDistance`), is the derived-mutation
   distance from `x` to `H k` when `ρ = 0`, and tends to it as `ρ` tends to `0` from above, the
   limit of no recombination. -/
theorem derivedDistance_tree_reconstruction {n L : ℕ} (G : MutatedGenealogy n L) :
    (∀ i j, G.distance i j = G.pathMutations i (G.mrca i j)) ∧
    (∀ i j j', G.mrca i j ⊂ G.mrca i j' → G.distance i j ≤ G.distance i j' ∧
      ((∃ s, G.mrca i j ⊆ G.branch s ∧ G.branch s ⊂ G.mrca i j') →
        G.distance i j < G.distance i j')) ∧
    (G.EveryBranchMutated → ∀ σ : Finset (Finset (Fin n)) × Finset (Finset (Fin n)),
      Relation.ReflTransGen (BuilderStep fun i j => (G.distance i j : ℝ))
        (univ.image ({·}), univ.image ({·})) σ →
      (∀ A ∈ σ.1, ∀ B ∈ σ.1, A ≠ B →
        (IsMutualNearest (fun i j => (G.distance i j : ℝ)) σ.1 A B ↔ A ∪ B ∈ G.clusters) ∧
        (IsMutualNearestAvg (fun i j => (G.distance i j : ℝ)) σ.1 A B ↔
          A ∪ B ∈ G.clusters)) ∧
      (2 ≤ #σ.1 → ∃ A B, IsMutualNearest (fun i j => (G.distance i j : ℝ)) σ.1 A B) ∧
      (∀ σ', BuilderStep (fun i j => (G.distance i j : ℝ)) σ σ' → #σ'.1 + 1 = #σ.1) ∧
      ((∀ σ', ¬ BuilderStep (fun i j => (G.distance i j : ℝ)) σ σ') →
        σ = ({univ}, G.clusters))) ∧
    (∀ {K : ℕ} (T : ℕ) (x : ℕ → Bool) (H : Fin K → ℕ → Bool) (ℓ : Fin (T + 1)) (k : Fin K)
      {p : ℝ}, 0 < p → p < 1 → p ≠ 1 / 2 →
      lsDistance T 0 p x H ℓ k = derivedDistance (fun t : Fin (T + 1) => x t) (fun t => H k t) ∧
      Tendsto (fun ρ => lsDistance T ρ p x H ℓ k) (𝓝[>] 0)
        (𝓝 (derivedDistance (fun t : Fin (T + 1) => x t) fun t => H k t))) := by
  refine ⟨G.distance_eq_pathMutations, fun i j j' h => ?_, fun hE σ hσ => ?_,
    fun T x H ℓ k _ hp0 hp1 hp => ⟨lsDistance_zero T x H ℓ k hp0 hp1 hp,
      tendsto_lsDistance T x H ℓ k hp0 hp1 hp⟩⟩
  · rw [G.distance_eq_add h]
    refine ⟨Nat.le_add_right _ _, fun ⟨s, hs⟩ => Nat.lt_add_of_pos_right (card_pos.mpr ⟨s, ?_⟩)⟩
    simpa using hs
  obtain ⟨hP, hF⟩ := G.inv_of_reflTransGen hσ
  have hiff : ∀ A ∈ σ.1, ∀ B ∈ σ.1, A ≠ B →
      (IsMutualNearest (fun i j => (G.distance i j : ℝ)) σ.1 A B ↔ A ∪ B ∈ G.clusters) :=
    fun A hA B hB hAB => ⟨G.union_mem_of_isMutualNearest hP,
      G.isMutualNearest_of_union_mem hP hE hA hB hAB⟩
  have hex : 2 ≤ #σ.1 → ∃ A B, IsMutualNearest (fun i j => (G.distance i j : ℝ)) σ.1 A B := by
    intro h2
    obtain ⟨A, hA, B, hB, hAB, hU⟩ := G.exists_siblings hP h2
    exact ⟨A, B, G.isMutualNearest_of_union_mem hP hE hA hB hAB hU⟩
  refine ⟨fun A hA B hB hAB => ⟨hiff A hA B hB hAB, ⟨G.union_mem_of_isMutualNearestAvg hP hE,
      G.isMutualNearestAvg_of_union_mem hP hA hB hAB⟩⟩, hex, ?_, ?_⟩
  · intro σ' hs
    cases hs with
    | @merge P F A B hAB' =>
    obtain ⟨hA, hB, hAB, -⟩ := hAB'
    exact G.card_merge hP hA hB hAB
  · intro hstop
    have hlt : #σ.1 < 2 := by
      by_contra h2
      obtain ⟨A, B, hAB⟩ := hex (not_lt.mp h2)
      obtain ⟨P, F⟩ := σ
      exact hstop _ (BuilderStep.merge hAB)
    obtain ⟨x₀, hx₀⟩ := G.nonempty_of_mem_clusters G.univ_mem_clusters
    obtain ⟨Z, hZ, -⟩ := hP.2.1 x₀
    have h1 : #σ.1 = 1 := by
      have := card_pos.mpr ⟨Z, hZ⟩
      omega
    obtain ⟨Z', hZ'⟩ := card_eq_one.mp h1
    have hZuniv : Z' = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨Y, hY, hxY⟩ := hP.2.1 x
      rw [hZ', mem_singleton] at hY
      exact hY ▸ hxY
    obtain ⟨P, F⟩ := σ
    simp only at hZ' hF
    subst hZuniv
    rw [hZ'] at hF ⊢
    rw [hF]
    congr 1
    ext X
    simp only [mem_filter, mem_singleton, exists_eq_left, subset_univ, and_true]

end Domains.Biology.PopulationGenetics.Coalescent.DerivedMutationDistance
