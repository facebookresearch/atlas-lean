/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent

/-!
# Compact coalescent histories: regrouping the sum over coalescent histories

Degnan and Salter (2005) compute the probability of a gene tree topology given a species tree
under the multispecies coalescent, with one gene sampled per species, as a sum over
**coalescent histories**, the assignments of the coalescences of the gene tree to branches of the
species tree. Wu (2016, Section 2.2, eq. (1)) states this sum for a gene tree `T_g` with several
sampled lineages per species, whose coalescences may happen on leaf branches too:
`P(T_g | T_s) = ∑_h ∏_b (w_b(h) / d_b(h)) p_{u_b(h) v_b(h)}(λ_b)`, where `u_b(h)` and `v_b(h)`
are the numbers of lineages at the bottom and the top of the branch `b`, `p_{uv}(λ)` is Tavaré's
probability that `u` lineages have `v` ancestors after time `λ`,
`d_b = ∏_{i = v_b + 1}^{u_b} C(i, 2)` counts the orders of pairwise mergers from `u_b` to `v_b`
lineages, and `w_b(h) = c_b(h)! ∏_{x ∈ C_b(h)} 1 / n_x(h, b)` counts those compatible with
`T_g`. This file takes the right side of eq. (1), the **coalescent-history sum**, as given: that
it is the probability under the multispecies coalescent is not derived here. Wu (2016) groups
the histories by their **compact histories**,
the upper lineage counts `v_b` of the non-root branches: these determine all lineage counts
(Lemma 3.1), so the factors `p_{u_b v_b}(λ_b) / d_b` come out of the sum over the histories with a
given compact history, and what is left, the coalescent coefficient `C(ch)`, satisfies a
recurrence over the nodes of `T_g` (eqs. (5)–(9)). There are polynomially many compact histories
in the number of lineages for a fixed species tree, against a number of histories that can grow
exponentially.

The species tree is a `SpeciesTree s` of the multispecies coalescent in which each species labels
at most one leaf (`T.shape.leaves.Nodup`); its branches are named by their clusters, the set of
species below each, so that inclusion of clusters is descent of branches. Several lineages may be
sampled per species, so leaf branches carry coalescences and lengths (`leafLength`), which
`SpeciesTree` does not record. The gene tree is a planar rooted binary tree `PlaneTree α` on the
sampled lineages, the lineage `a` coming from the species `pop a`; a coalescent history is the
gene tree with a branch assigned to each coalescence (`History`, `histories`).

## Main definitions

* `histories T pop g`: the coalescent histories of `g` in `T`.
* `upperCount`, `lowerCount`, `coalCount`: the counts `v_b(h)`, `u_b(h)` and `|C_b(h)|`;
  `invCoalProd b h = ∏_{x ∈ C_b(h)} 1 / n_x(h, b)`, `mergeWeight b h = w_b(h)`,
  `numMergeSeqs u v = d_{uv}`, `branchProb` the factor `p_{uv}(λ_b)`, and `historyTerm` the term
  of a history in the coalescent-history sum.
* `compact T pop h` and `compactHistories T pop g`: compact histories; `upperOf`, `lowerOf`,
  `coalOf`: the counts they determine; `coalescentCoeff`: the coalescent coefficient `C(ch)`.
* `restrictedCoeff`: Wu's coefficient `C₂(g, b, n)`, by his recurrence over the gene tree, for
  counts `n` on the branches extended by zero to the other sets of species.

## Main results

* `sum_histories_eq_sum_compactHistories`: Lemma 3.1, the regrouping of the coalescent-history
  sum (eq. (5)), the recurrence for the coalescent coefficient, and Wu's bound `n^(m - 1)` on the
  number of compact histories, together. Its parts are `upperCount_eq_upperOf`,
  `lowerCount_eq_lowerOf`, `coalCount_eq_coalOf`, `sum_historyTerm_eq_sum_compactHistories`,
  `coalescentCoeff_eq_sum_restrictedCoeff` (with `restrictedCoeff_eq_sum`) and
  `card_compactHistories_le`.
* `coalescentCoeff_eq_restrictedCoeff_taxa`: Wu's eq. (7), when every species is sampled.

Not covered: the identification of the coalescent-history sum with the probability of the gene
tree under the multispecies coalescent (`geneTreeProb` in `MultispeciesCoalescent` samples one
lineage per species, and its agreement with the sum is checked on three species in the tests);
the running time `O(m³ n^(2m+1))` of Wu's algorithm, of which the bound on the number of compact
histories is only one ingredient; multifurcating gene trees.

## References

* J. H. Degnan and L. A. Salter, "Gene tree distributions under the coalescent process",
  Evolution 59 (2005) 24–37: the sum over coalescent histories for one gene sampled per
  species.
* Y. Wu, "An algorithm for computing the gene tree probability under the multispecies coalescent
  and its application in the inference of population tree", Bioinformatics 32(12) (2016)
  i225–i233: Section 2.2, eqs. (1)–(4), the sum for several lineages per species; Section 3,
  eqs. (5)–(9), Lemma 3.1 and Section 3.4.
-/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.Phylogenetics.TreeCount

namespace Domains.Biology.PopulationGenetics.CompactCoalescentHistories

variable {s : ℕ} {α : Type*}

/-! ### Branches of a species tree -/

/-- The vertex of the species tree `T` at the lower end of the branch named by the cluster `b`
(the set of species below the branch), as a subtree of `T`. When each species labels at most one
leaf of `T` and `b` is a cluster of `T`, this subtree is the one whose species are `b`. -/
def subtreeOf : SpeciesTree s → Finset (Fin s) → SpeciesTree s
  | .leaf i, _ => .leaf i
  | .node l r t, b =>
    if b = l.taxa ∪ r.taxa then .node l r t
    else if b ⊆ l.taxa then subtreeOf l b else subtreeOf r b

/-- The length `λ_b`, in coalescent units, of the branch of `T` named by the cluster `b`: the
length that `SpeciesTree` stores above an internal vertex, and `leafLength i` for the leaf branch
of the species `i`. (`SpeciesTree` records no leaf branch lengths, since with one lineage per
species nothing happens there; with several lineages per species coalescences happen on leaf
branches too.) The value on the root branch is not used. -/
def branchLength (T : SpeciesTree s) (leafLength : Fin s → ℝ) (b : Finset (Fin s)) : ℝ :=
  match subtreeOf T b with
  | .leaf i => leafLength i
  | .node _ _ t => t

/-! ### Coalescent histories -/

/-- A gene tree whose coalescences are each assigned a branch of the species tree, named by its
cluster: `leaf a` is the sampled lineage `a`, and `node b l r` is the coalescence of the lineages
of `l` and `r` on the branch `b`. The coalescent histories of a gene tree `g` are the trees of
this kind given by `histories`; their underlying gene tree (`History.geneTree`) is `g`. -/
inductive History (α : Type*) (s : ℕ) where
  /-- The sampled lineage `a`. -/
  | leaf : α → History α s
  /-- The coalescence of the lineages of `l` and `r` on the species-tree branch `b`. -/
  | node : Finset (Fin s) → History α s → History α s → History α s
  deriving DecidableEq

namespace History

/-- The gene tree of a history: forget the branches assigned to its coalescences. -/
def geneTree : History α s → PlaneTree α
  | leaf a => .leaf a
  | node _ l r => .node l.geneTree r.geneTree

end History

open History

/-- The branch of the species tree, named by its cluster, at which a node of a history sits: a
sampled lineage `a` starts at the bottom of the leaf branch of its species `pop a`, and a
coalescence sits on the branch assigned to it. -/
def loc (pop : α → Fin s) : History α s → Finset (Fin s)
  | .leaf a => {pop a}
  | .node b _ _ => b

/-- The **coalescent histories** (Degnan and Salter 2005; Wu 2016) of the gene tree `g` in the
species tree `T`, where the sampled lineage `a` comes from the species `pop a`: the assignments of a
branch of `T`, named by its cluster, to each coalescence (internal node) of `g`, such that each
child of a coalescence sits on the branch of that coalescence or below it (`loc ⊆`). For a sampled
lineage this says that its species is below the branch of the coalescence; when each species
labels at most one leaf of `T`, inclusion of clusters is descent of branches, so these are the
assignments in which every coalescence happens on a branch ancestral to the lineages it joins,
compatibly with the order of the coalescences in `g`. A gene tree sampling a species outside `T`
has no history. -/
def histories (T : SpeciesTree s) (pop : α → Fin s) : PlaneTree α → Finset (History α s)
  | .leaf a => if pop a ∈ T.taxa then {.leaf a} else ∅
  | .node l r =>
    ((T.clusters ×ˢ (histories T pop l ×ˢ histories T pop r)).filter fun x =>
      loc pop x.2.1 ⊆ x.1 ∧ loc pop x.2.2 ⊆ x.1).map
      ⟨fun x => .node x.1 x.2.1 x.2.2, fun x y h => by
        obtain ⟨b, l, r⟩ := x
        obtain ⟨b', l', r'⟩ := y
        cases h
        rfl⟩

/-- The number of sampled lineages of the gene tree `g` whose species is in `b`; for the leaf
branch `{i}`, the sample size of the species `i`. -/
def sampleCount (pop : α → Fin s) (g : PlaneTree α) (b : Finset (Fin s)) : ℕ :=
  g.leaves.countP fun a => pop a ∈ b

/-- The **upper lineage count** `v_b(h)`: the number of lineages of the history `h` at the top of
the branch `b`. A node sitting on `b` or below it (`loc ⊆ b`) contributes one lineage, the
ancestor of its subtree; otherwise its two subtrees contribute theirs. A sampled lineage reached
this way has not coalesced below the top of `b`, and contributes itself if its species is
below `b`. -/
def upperCount (pop : α → Fin s) (b : Finset (Fin s)) : History α s → ℕ
  | .leaf a => if pop a ∈ b then 1 else 0
  | .node c l r => if c ⊆ b then 1 else upperCount pop b l + upperCount pop b r

/-- The **lower lineage count** `u_b(h)`: the number of lineages of the history `h` entering the
branch `b` from below. A coalescence on a branch strictly below `b` (`loc ⊂ b`) contributes one
lineage; otherwise its two subtrees contribute theirs. A sampled lineage reached this way has not
coalesced below `b`, and contributes itself if its species is below `b` (at the bottom of its leaf
branch, for `b` that branch). -/
def lowerCount (pop : α → Fin s) (b : Finset (Fin s)) : History α s → ℕ
  | .leaf a => if pop a ∈ b then 1 else 0
  | .node c l r => if c ⊂ b then 1 else lowerCount pop b l + lowerCount pop b r

/-- The number `|C_b(h)|` of coalescences of the history `h` on the branch `b`; for a coalescence
`x` on `b`, `coalCount b x` (of the subtree at `x`) is the number `n_x(h, b)` of coalescences on
`b` below and including `x`. -/
def coalCount (b : Finset (Fin s)) : History α s → ℕ
  | .leaf _ => 0
  | .node c l r => (if c = b then 1 else 0) + coalCount b l + coalCount b r

/-- The product `∏_{x ∈ C_b(h)} 1 / n_x(h, b)` over the coalescences `x` of the history `h` on the
branch `b`, where `n_x(h, b)` is the number of coalescences on `b` below and including `x`. -/
noncomputable def invCoalProd (b : Finset (Fin s)) : History α s → ℝ
  | .leaf _ => 1
  | .node c l r =>
    (if c = b then ((coalCount b (.node c l r) : ℕ) : ℝ)⁻¹ else 1) * invCoalProd b l *
      invCoalProd b r

/-- The weight `w_b(h) = c_b(h)! ∏_{x ∈ C_b(h)} 1 / n_x(h, b)` (Wu 2016, eq. (4)): the number of
orders of the coalescences of the history `h` on the branch `b` that are compatible with its gene
tree, with `c_b(h) = |C_b(h)|`. -/
noncomputable def mergeWeight (b : Finset (Fin s)) (h : History α s) : ℝ :=
  ((coalCount b h).factorial : ℝ) * invCoalProd b h

/-- `d_{uv} = ∏_{i = v + 1}^{u} C(i, 2)` (Wu 2016, eq. (3), with the limits of the printed product
corrected, as in its description in words and in Degnan and Salter 2005): for `v ≤ u`, the number
of sequences of pairwise mergers that take `u` lineages to `v` lineages (`0` for `v = 0 < u`). For
`v > u`, where no sequence exists, the empty product `1` is a convention; such counts do not occur
on the branches of a coalescent history. -/
def numMergeSeqs (u v : ℕ) : ℕ :=
  ∏ i ∈ Ioc v u, i.choose 2

/-- The factor `p_{uv}(λ_b)` of the branch `b`, for `u` lineages entering it and `v` leaving it:
`1` on the root branch, `1` when no lineage enters (`u = 0`), and Tavaré's closed form
`tavareProb u v λ_b` otherwise. On the counts of a coalescent history these are probabilities:
the root branch has infinite length and its lineages coalesce to one (`p_{u1}(∞) = 1` for
`u ≥ 1`), an empty branch stays empty (`p_{00} = 1`), and Tavaré's closed form is the probability
that `u` lineages have `v` ancestors after time `λ_b` for `1 ≤ v ≤ u` and `λ_b ≥ 0`. Its other
values are conventions, not probabilities in general: `1` on the root branch for `v ≠ 1`, `1`
for `u = 0 < v`, and Tavaré's closed form outside `1 ≤ v ≤ u` or for `λ_b < 0`; such counts do
not occur on the branches of a coalescent history. -/
noncomputable def branchProb (T : SpeciesTree s) (leafLength : Fin s → ℝ) (b : Finset (Fin s))
    (u v : ℕ) : ℝ :=
  if b = T.taxa ∨ u = 0 then 1 else tavareProb u v (branchLength T leafLength b)

/-- The term of the history `h` in the coalescent-history sum (Wu 2016, eq. (1)),
`∏_b (w_b(h) / d_b(h)) p_{u_b(h) v_b(h)}(λ_b)`, the product over the branches `b` of `T`, with
`d_b(h) = d_{u_b(h) v_b(h)}`. -/
noncomputable def historyTerm (T : SpeciesTree s) (leafLength : Fin s → ℝ) (pop : α → Fin s)
    (h : History α s) : ℝ :=
  ∏ b ∈ T.clusters, mergeWeight b h / (numMergeSeqs (lowerCount pop b h) (upperCount pop b h) : ℝ) *
    branchProb T leafLength b (lowerCount pop b h) (upperCount pop b h)

/-! ### Compact coalescent histories -/

/-- The **compact coalescent history** of the history `h` (Wu 2016): its upper lineage counts on
the non-root branches of `T`, as a function of the branch's cluster that vanishes off them. -/
def compact (T : SpeciesTree s) (pop : α → Fin s) (h : History α s) : Finset (Fin s) → ℕ :=
  fun b => if b ∈ T.clusters.erase T.taxa then upperCount pop b h else 0

/-- The compact coalescent histories `CH(T_g | T_s)` of the gene tree `g` in the species tree
`T`: those of its coalescent histories. -/
def compactHistories (T : SpeciesTree s) (pop : α → Fin s) (g : PlaneTree α) :
    Finset (Finset (Fin s) → ℕ) :=
  (histories T pop g).image (compact T pop)

/-- The upper lineage count `v_b(ch)` of the branch `b` given by the compact history `ch`: the
recorded count on a non-root branch, and `1` on the root branch. -/
def upperOf (T : SpeciesTree s) (ch : Finset (Fin s) → ℕ) (b : Finset (Fin s)) : ℕ :=
  if b = T.taxa then 1 else ch b

/-- The lower lineage count `u_b(ch)` of the branch `b` given by the compact history `ch`: the
sample size of the species on a leaf branch, and `v_x(ch) + v_y(ch)` on the branch above an
internal vertex with daughter branches `x` and `y`. -/
def lowerOf (T : SpeciesTree s) (pop : α → Fin s) (g : PlaneTree α) (ch : Finset (Fin s) → ℕ)
    (b : Finset (Fin s)) : ℕ :=
  match subtreeOf T b with
  | .leaf _ => sampleCount pop g b
  | .node l r _ => upperOf T ch l.taxa + upperOf T ch r.taxa

/-- The number `c_b(ch) = u_b(ch) - v_b(ch)` of coalescences on the branch `b` given by the
compact history `ch`. -/
def coalOf (T : SpeciesTree s) (pop : α → Fin s) (g : PlaneTree α) (ch : Finset (Fin s) → ℕ)
    (b : Finset (Fin s)) : ℕ :=
  lowerOf T pop g ch b - upperOf T ch b

/-- The **coalescent coefficient** of the compact history `ch` (Wu 2016, eq. (6)):
`C(ch) = ∏_b c_b(ch)! ∑_{h ∈ H(ch)} ∏_b ∏_{x ∈ C_b(h)} 1 / n_x(h)`, the products over the branches
of `T`, where `H(ch)` is the set of coalescent histories of `g` whose compact history is `ch`. -/
noncomputable def coalescentCoeff (T : SpeciesTree s) (pop : α → Fin s) (g : PlaneTree α)
    (ch : Finset (Fin s) → ℕ) : ℝ :=
  (∏ b ∈ T.clusters, ((coalOf T pop g ch b).factorial : ℝ)) *
    ∑ h ∈ (histories T pop g).filter (compact T pop · = ch), ∏ b ∈ T.clusters, invCoalProd b h

/-! ### Clusters of species trees -/

private theorem mem_taxa_iff_mem_leaves : ∀ (T : SpeciesTree s) (i : Fin s),
    i ∈ T.taxa ↔ i ∈ T.shape.leaves
  | .leaf j, i => by simp [SpeciesTree.taxa, SpeciesTree.shape, PlaneTree.leaves]
  | .node l r _, i => by
    simp [SpeciesTree.taxa, SpeciesTree.shape, PlaneTree.leaves, mem_taxa_iff_mem_leaves l,
      mem_taxa_iff_mem_leaves r]

private theorem taxa_nonempty : ∀ T : SpeciesTree s, T.taxa.Nonempty
  | .leaf i => singleton_nonempty i
  | .node l _ _ => (taxa_nonempty l).mono subset_union_left

private theorem taxa_mem_clusters : ∀ T : SpeciesTree s, T.taxa ∈ T.clusters
  | .leaf _ => mem_singleton_self _
  | .node _ _ _ => mem_insert_self _ _

private theorem subset_taxa_of_mem_clusters : ∀ {T : SpeciesTree s} {c : Finset (Fin s)},
    c ∈ T.clusters → c ⊆ T.taxa
  | .leaf _, c, hc => by rw [mem_singleton.1 hc]; rfl
  | .node l r _, c, hc => by
    simp only [SpeciesTree.clusters, mem_insert, mem_union] at hc
    rcases hc with rfl | hc | hc
    · exact subset_refl _
    · exact (subset_taxa_of_mem_clusters hc).trans subset_union_left
    · exact (subset_taxa_of_mem_clusters hc).trans subset_union_right

private theorem nonempty_of_mem_clusters : ∀ {T : SpeciesTree s} {c : Finset (Fin s)},
    c ∈ T.clusters → c.Nonempty
  | .leaf i, c, hc => by rw [mem_singleton.1 hc]; exact singleton_nonempty i
  | .node l r _, c, hc => by
    simp only [SpeciesTree.clusters, mem_insert, mem_union] at hc
    rcases hc with rfl | hc | hc
    · exact (taxa_nonempty l).mono subset_union_left
    · exact nonempty_of_mem_clusters hc
    · exact nonempty_of_mem_clusters hc

private theorem singleton_mem_clusters : ∀ {T : SpeciesTree s} {i : Fin s},
    i ∈ T.taxa → {i} ∈ T.clusters
  | .leaf j, i, hi => by
    rw [SpeciesTree.taxa, mem_singleton] at hi
    rw [hi]; exact mem_singleton_self _
  | .node l r _, i, hi => by
    simp only [SpeciesTree.taxa, mem_union] at hi
    simp only [SpeciesTree.clusters, mem_insert, mem_union]
    rcases hi with hi | hi
    · exact .inr (.inl (singleton_mem_clusters hi))
    · exact .inr (.inr (singleton_mem_clusters hi))

private theorem nodup_node {l r : SpeciesTree s} {t : ℝ}
    (h : (SpeciesTree.node l r t).shape.leaves.Nodup) :
    l.shape.leaves.Nodup ∧ r.shape.leaves.Nodup ∧ Disjoint l.taxa r.taxa := by
  simp only [SpeciesTree.shape, PlaneTree.leaves, Multiset.nodup_add] at h
  refine ⟨h.1, h.2.1, disjoint_left.2 fun i hl hr => ?_⟩
  rw [mem_taxa_iff_mem_leaves] at hl hr
  exact Multiset.disjoint_left.1 h.2.2 hl hr

/-- `IsSub S T`: `S` is the subtree of `T` at one of its vertices. -/
private inductive IsSub : SpeciesTree s → SpeciesTree s → Prop
  | refl (T : SpeciesTree s) : IsSub T T
  | left {S l : SpeciesTree s} (r : SpeciesTree s) (t : ℝ) : IsSub S l → IsSub S (.node l r t)
  | right {S r : SpeciesTree s} (l : SpeciesTree s) (t : ℝ) : IsSub S r → IsSub S (.node l r t)

private theorem IsSub.taxa_subset : ∀ {S T : SpeciesTree s}, IsSub S T → S.taxa ⊆ T.taxa
  | _, _, .refl _ => subset_refl _
  | _, _, .left _ _ h => h.taxa_subset.trans subset_union_left
  | _, _, .right _ _ h => h.taxa_subset.trans subset_union_right

private theorem IsSub.clusters_subset : ∀ {S T : SpeciesTree s}, IsSub S T →
    S.clusters ⊆ T.clusters
  | _, _, .refl _ => subset_refl _
  | _, _, .left _ _ h => h.clusters_subset.trans
      ((subset_union_left).trans (subset_insert _ _))
  | _, _, .right _ _ h => h.clusters_subset.trans
      ((subset_union_right).trans (subset_insert _ _))

private theorem IsSub.nodup : ∀ {S T : SpeciesTree s}, IsSub S T → T.shape.leaves.Nodup →
    S.shape.leaves.Nodup
  | _, _, .refl _, hT => hT
  | _, _, .left _ _ h, hT => h.nodup (nodup_node hT).1
  | _, _, .right _ _ h, hT => h.nodup (nodup_node hT).2.1

private theorem IsSub.trans : ∀ {A B C : SpeciesTree s}, IsSub A B → IsSub B C → IsSub A C
  | _, _, _, h, .refl _ => h
  | _, _, _, h, .left _ _ h' => .left _ _ (h.trans h')
  | _, _, _, h, .right _ _ h' => .right _ _ (h.trans h')

private theorem subtreeOf_spec : ∀ {T : SpeciesTree s}, T.shape.leaves.Nodup →
    ∀ {b : Finset (Fin s)}, b ∈ T.clusters → IsSub (subtreeOf T b) T ∧ (subtreeOf T b).taxa = b
  | .leaf i, _, b, hb => by
    rw [SpeciesTree.clusters, mem_singleton] at hb
    subst hb
    exact ⟨.refl _, rfl⟩
  | .node l r t, hT, b, hb => by
    obtain ⟨hl, hr, hd⟩ := nodup_node hT
    simp only [SpeciesTree.clusters, mem_insert, mem_union] at hb
    by_cases h1 : b = l.taxa ∪ r.taxa
    · rw [subtreeOf, ite_eq_left h1]
      exact ⟨.refl _, h1.symm⟩
    · rcases hb with hb | hb | hb
      · exact absurd hb h1
      · rw [subtreeOf, ite_eq_right h1, ite_eq_left (subset_taxa_of_mem_clusters hb)]
        obtain ⟨h3, h4⟩ := subtreeOf_spec hl hb
        exact ⟨.left _ _ h3, h4⟩
      · have h2 : ¬ b ⊆ l.taxa := fun h => by
          obtain ⟨i, hi⟩ := nonempty_of_mem_clusters hb
          exact disjoint_left.1 hd (h hi) (subset_taxa_of_mem_clusters hb hi)
        rw [subtreeOf, ite_eq_right h1, ite_eq_right h2]
        obtain ⟨h3, h4⟩ := subtreeOf_spec hr hb
        exact ⟨.right _ _ h3, h4⟩

/-- A cluster of a species tree in which each species labels at most one leaf either is a
cluster of the subtree `S`, or contains the species of `S`, or is disjoint from them. -/
private theorem cluster_trichotomy {S : SpeciesTree s} : ∀ {T : SpeciesTree s},
    T.shape.leaves.Nodup → IsSub S T → ∀ {c : Finset (Fin s)}, c ∈ T.clusters →
      c ∈ S.clusters ∨ S.taxa ⊆ c ∨ Disjoint c S.taxa
  | _, _, .refl _, _, hc => .inl hc
  | .node l r _, hT, .left _ _ hS, c, hc => by
    obtain ⟨hl, -, hd⟩ := nodup_node hT
    simp only [SpeciesTree.clusters, mem_insert, mem_union] at hc
    rcases hc with rfl | hc | hc
    · exact .inr (.inl (hS.taxa_subset.trans subset_union_left))
    · exact cluster_trichotomy hl hS hc
    · exact .inr (.inr ((hd.symm.mono_left (subset_taxa_of_mem_clusters hc)).mono_right
        hS.taxa_subset))
  | .node l r _, hT, .right _ _ hS, c, hc => by
    obtain ⟨-, hr, hd⟩ := nodup_node hT
    simp only [SpeciesTree.clusters, mem_insert, mem_union] at hc
    rcases hc with rfl | hc | hc
    · exact .inr (.inl (hS.taxa_subset.trans subset_union_right))
    · exact .inr (.inr ((hd.mono_left (subset_taxa_of_mem_clusters hc)).mono_right
        hS.taxa_subset))
    · exact cluster_trichotomy hr hS hc

/-- The clusters of a species tree in which each species labels at most one leaf form a
hierarchy: a cluster strictly inside the cluster of a vertex is inside one of its two daughter
clusters. -/
private theorem laminar {T l r : SpeciesTree s} {t : ℝ} (hT : T.shape.leaves.Nodup)
    (hS : IsSub (.node l r t) T) {c : Finset (Fin s)} (hc : c ∈ T.clusters)
    (hcb : c ⊂ l.taxa ∪ r.taxa) : c ⊆ l.taxa ∨ c ⊆ r.taxa := by
  rcases cluster_trichotomy hT hS hc with h | h | h
  · simp only [SpeciesTree.clusters, mem_insert, mem_union] at h
    rcases h with h | h | h
    · exact absurd h (ne_of_ssubset hcb)
    · exact .inl (subset_taxa_of_mem_clusters h)
    · exact .inr (subset_taxa_of_mem_clusters h)
  · exact absurd h hcb.2
  · obtain ⟨i, hi⟩ := nonempty_of_mem_clusters hc
    exact absurd (hcb.1 hi) (disjoint_left.1 h hi)

/-! ### Lineage counts of a history -/

variable {T : SpeciesTree s} {pop : α → Fin s}

-- Membership in the histories of a sampled lineage.
theorem mem_histories_leaf {a : α} {h : History α s} :
    h ∈ histories T pop (.leaf a) ↔ pop a ∈ T.taxa ∧ h = .leaf a := by
  simp only [histories]
  split_ifs with ha <;> simp [ha]

-- Membership in the histories of a coalescence.
theorem mem_histories_node {l r : PlaneTree α} {h : History α s} :
    h ∈ histories T pop (.node l r) ↔ ∃ b hl hr, b ∈ T.clusters ∧ hl ∈ histories T pop l ∧
      hr ∈ histories T pop r ∧ loc pop hl ⊆ b ∧ loc pop hr ⊆ b ∧ h = .node b hl hr := by
  simp only [histories, mem_map, mem_filter, mem_product,
    Prod.exists]
  constructor
  · rintro ⟨b, hl, hr, ⟨⟨hb, hhl, hhr⟩, hlb, hrb⟩, rfl⟩
    exact ⟨b, hl, hr, hb, hhl, hhr, hlb, hrb, rfl⟩
  · rintro ⟨b, hl, hr, hb, hhl, hhr, hlb, hrb, rfl⟩
    exact ⟨b, hl, hr, ⟨⟨hb, hhl, hhr⟩, hlb, hrb⟩, rfl⟩

-- A coalescent history of `g` has gene tree `g`.
theorem geneTree_of_mem_histories : ∀ {g : PlaneTree α} {h : History α s},
    h ∈ histories T pop g → h.geneTree = g
  | .leaf _, _, hh => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    rfl
  | .node _ _, _, hh => by
    obtain ⟨_, _, _, -, hhl, hhr, -, -, rfl⟩ := mem_histories_node.1 hh
    simp only [History.geneTree, geneTree_of_mem_histories hhl, geneTree_of_mem_histories hhr]

private theorem loc_mem_clusters {g : PlaneTree α} {h : History α s}
    (hh : h ∈ histories T pop g) : loc pop h ∈ T.clusters := by
  cases g with
  | leaf a =>
    obtain ⟨ha, rfl⟩ := mem_histories_leaf.1 hh
    exact singleton_mem_clusters ha
  | node gl gr =>
    obtain ⟨b, _, _, hb, -, -, -, -, rfl⟩ := mem_histories_node.1 hh
    exact hb

private theorem upperCount_of_loc_subset {b : Finset (Fin s)} :
    ∀ {h : History α s}, loc pop h ⊆ b → upperCount pop b h = 1
  | .leaf a, hb => by
    simp only [loc, singleton_subset_iff] at hb
    simp [upperCount, hb]
  | .node c _ _, hb => by
    simp only [loc] at hb
    simp [upperCount, hb]

/-- No coalescence of a history sitting on or below `c` is on a branch `b ⊄ c`. -/
private theorem coalCount_eq_zero {b c : Finset (Fin s)} (hbc : ¬ b ⊆ c) :
    ∀ {g : PlaneTree α} {h : History α s}, h ∈ histories T pop g → loc pop h ⊆ c →
      coalCount b h = 0
  | .leaf _, _, hh, _ => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    rfl
  | .node _ _, _, hh, hc => by
    obtain ⟨d, hl, hr, -, hhl, hhr, hld, hrd, rfl⟩ := mem_histories_node.1 hh
    simp only [loc] at hc
    have hdb : d ≠ b := fun h => hbc (h ▸ hc)
    simp only [coalCount, hdb, ite_false, coalCount_eq_zero hbc hhl (hld.trans hc),
      coalCount_eq_zero hbc hhr (hrd.trans hc)]

/-- No lineage of a history sitting on or below a branch disjoint from `b` reaches the top
of `b`. -/
private theorem upperCount_eq_zero {b : Finset (Fin s)} :
    ∀ {g : PlaneTree α} {h : History α s}, h ∈ histories T pop g → Disjoint (loc pop h) b →
      upperCount pop b h = 0
  | .leaf a, _, hh, hd => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    simp only [loc, disjoint_singleton_left] at hd
    simp [upperCount, hd]
  | .node _ _, _, hh, hd => by
    obtain ⟨c, hl, hr, hc, hhl, hhr, hlc, hrc, rfl⟩ := mem_histories_node.1 hh
    simp only [loc] at hd
    have hcb : ¬ c ⊆ b := fun h => by
      obtain ⟨i, hi⟩ := nonempty_of_mem_clusters hc
      exact disjoint_left.1 hd hi (h hi)
    simp only [upperCount, hcb, ite_false, upperCount_eq_zero hhl (hd.mono_left hlc),
      upperCount_eq_zero hhr (hd.mono_left hrc)]

-- `c_b(h) + v_b(h) = u_b(h)`: each coalescence on `b` joins two lineages into one.
theorem coalCount_add_upperCount (b : Finset (Fin s)) :
    ∀ {g : PlaneTree α} {h : History α s}, h ∈ histories T pop g →
      coalCount b h + upperCount pop b h = lowerCount pop b h
  | .leaf _, _, hh => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    simp [coalCount, upperCount, lowerCount]
  | .node _ _, _, hh => by
    obtain ⟨c, hl, hr, hc, hhl, hhr, hlc, hrc, rfl⟩ := mem_histories_node.1 hh
    have el := coalCount_add_upperCount b hhl
    have er := coalCount_add_upperCount b hhr
    simp only [coalCount, upperCount, lowerCount]
    by_cases hcb : c ⊆ b
    · by_cases hceq : c = b
      · subst hceq
        have h1 := upperCount_of_loc_subset (pop := pop) hlc
        have h2 := upperCount_of_loc_subset (pop := pop) hrc
        simp only [ite_true, subset_refl, ssubset_irrefl, ite_false]
        omega
      · have hss : c ⊂ b := Finset.ssubset_iff_subset_ne.2 ⟨hcb, hceq⟩
        have hbc : ¬ b ⊆ c := fun h => hceq (subset_antisymm hcb h)
        simp only [hceq, hcb, hss, ite_true, ite_false, coalCount_eq_zero hbc hhl hlc,
          coalCount_eq_zero hbc hhr hrc]
    · have hss : ¬ c ⊂ b := fun h => hcb h.1
      have hne : c ≠ b := fun h => hcb (h ▸ subset_refl _)
      simp only [hne, hcb, hss, ite_false]
      omega

-- `v_root(h) = 1`: all lineages have coalesced at the top of the root branch.
theorem upperCount_taxa {g : PlaneTree α} {h : History α s} (hh : h ∈ histories T pop g) :
    upperCount pop T.taxa h = 1 :=
  upperCount_of_loc_subset (subset_taxa_of_mem_clusters (loc_mem_clusters hh))

-- On a branch `b` with no cluster strictly inside it, such as a leaf branch, `u_b(h)` is the
-- number of sampled lineages from the species of `b`.
theorem lowerCount_eq_sampleCount {b : Finset (Fin s)} (hb : ∀ c ∈ T.clusters, ¬ c ⊂ b) :
    ∀ {g : PlaneTree α} {h : History α s}, h ∈ histories T pop g →
      lowerCount pop b h = sampleCount pop g b
  | .leaf a, _, hh => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    by_cases ha : pop a ∈ b <;>
      simp [lowerCount, sampleCount, PlaneTree.leaves, ha, Multiset.countP_eq_card_filter,
        Multiset.filter_singleton]
  | .node gl gr, _, hh => by
    obtain ⟨c, hl, hr, hc, hhl, hhr, -, -, rfl⟩ := mem_histories_node.1 hh
    simp only [lowerCount, hb c hc, ite_false, lowerCount_eq_sampleCount hb hhl,
      lowerCount_eq_sampleCount hb hhr, sampleCount, PlaneTree.leaves, Multiset.countP_add]

/-- On the branch above an internal vertex with daughter clusters `L` and `R`, the lineages
entering from below are those leaving the tops of the two daughter branches. -/
private theorem lowerCount_node (hT : T.shape.leaves.Nodup) {l r : SpeciesTree s} {t : ℝ}
    (hS : IsSub (.node l r t) T) :
    ∀ {g : PlaneTree α} {h : History α s}, h ∈ histories T pop g →
      lowerCount pop (l.taxa ∪ r.taxa) h = upperCount pop l.taxa h + upperCount pop r.taxa h
  | .leaf a, _, hh => by
    have hd : Disjoint l.taxa r.taxa := (nodup_node (hS.nodup hT)).2.2
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    simp only [lowerCount, upperCount, mem_union]
    by_cases ha : pop a ∈ l.taxa
    · have hb : pop a ∉ r.taxa := disjoint_left.1 hd ha
      simp [ha, hb]
    · by_cases hb : pop a ∈ r.taxa <;> simp [ha, hb]
  | .node _ _, _, hh => by
    have hd : Disjoint l.taxa r.taxa := (nodup_node (hS.nodup hT)).2.2
    have hL : l.taxa ⊂ l.taxa ∪ r.taxa := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h => ?_⟩
      obtain ⟨i, hi⟩ := taxa_nonempty r
      have hil : i ∈ l.taxa := by rw [h]; exact mem_union_right _ hi
      exact disjoint_left.1 hd hil hi
    have hR : r.taxa ⊂ l.taxa ∪ r.taxa := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_right, fun h => ?_⟩
      obtain ⟨i, hi⟩ := taxa_nonempty l
      have hir : i ∈ r.taxa := by rw [h]; exact mem_union_left _ hi
      exact disjoint_left.1 hd hi hir
    obtain ⟨c, hl, hr, hc, hhl, hhr, hlc, hrc, rfl⟩ := mem_histories_node.1 hh
    have hcne := nonempty_of_mem_clusters hc
    simp only [lowerCount, upperCount]
    by_cases hcs : c ⊂ l.taxa ∪ r.taxa
    · rcases laminar hT hS hc hcs with hcl | hcr
      · have hcr : ¬ c ⊆ r.taxa := fun h => by
          obtain ⟨i, hi⟩ := hcne
          exact disjoint_left.1 hd (hcl hi) (h hi)
        have hdr : Disjoint c r.taxa := hd.mono_left hcl
        simp only [hcs, hcl, hcr, ite_true, ite_false,
          upperCount_eq_zero hhl (hdr.mono_left hlc), upperCount_eq_zero hhr (hdr.mono_left hrc)]
      · have hcl : ¬ c ⊆ l.taxa := fun h => by
          obtain ⟨i, hi⟩ := hcne
          exact disjoint_left.1 hd (h hi) (hcr hi)
        have hdl : Disjoint c l.taxa := hd.symm.mono_left hcr
        simp only [hcs, hcl, hcr, ite_true, ite_false,
          upperCount_eq_zero hhl (hdl.mono_left hlc), upperCount_eq_zero hhr (hdl.mono_left hrc)]
    · have h1 : ¬ c ⊆ l.taxa := fun h => hcs (h.trans_ssubset hL)
      have h2 : ¬ c ⊆ r.taxa := fun h => hcs (h.trans_ssubset hR)
      simp only [hcs, h1, h2, ite_false, lowerCount_node hT hS hhl, lowerCount_node hT hS hhr]
      omega

/-! ### A compact history determines the lineage counts -/

-- **Wu's Lemma 3.1**, upper counts: on every branch, `v_b(h) = v_b(ch)` for the compact history
-- `ch` of `h`.
theorem upperCount_eq_upperOf {g : PlaneTree α} {h : History α s} (hh : h ∈ histories T pop g)
    {b : Finset (Fin s)} (hb : b ∈ T.clusters) :
    upperCount pop b h = upperOf T (compact T pop h) b := by
  simp only [upperOf, compact]
  by_cases hbr : b = T.taxa
  · rw [ite_eq_left hbr, hbr, upperCount_taxa hh]
  · rw [ite_eq_right hbr, ite_eq_left (mem_erase.2 ⟨hbr, hb⟩)]

-- **Wu's Lemma 3.1**, lower counts: on every branch, `u_b(h) = u_b(ch)` for the compact history
-- `ch` of `h` (the sample size on a leaf branch, the sum of the daughters' upper counts on an
-- internal branch).
theorem lowerCount_eq_lowerOf (hT : T.shape.leaves.Nodup) {g : PlaneTree α} {h : History α s}
    (hh : h ∈ histories T pop g) {b : Finset (Fin s)} (hb : b ∈ T.clusters) :
    lowerCount pop b h = lowerOf T pop g (compact T pop h) b := by
  obtain ⟨hsub, htaxa⟩ := subtreeOf_spec hT hb
  rcases hS : subtreeOf T b with i | ⟨l, r, t⟩
  · rw [hS] at htaxa
    simp only [SpeciesTree.taxa] at htaxa
    subst htaxa
    simp only [lowerOf, hS]
    refine lowerCount_eq_sampleCount (fun c hc hci => ?_) hh
    rw [ssubset_singleton_iff] at hci
    exact (nonempty_of_mem_clusters hc).ne_empty hci
  · rw [hS] at htaxa hsub
    simp only [SpeciesTree.taxa] at htaxa
    subst htaxa
    simp only [lowerOf, hS]
    have hl : l.taxa ∈ T.clusters := hsub.clusters_subset
      (mem_insert_of_mem (mem_union_left _ (taxa_mem_clusters l)))
    have hr : r.taxa ∈ T.clusters := hsub.clusters_subset
      (mem_insert_of_mem (mem_union_right _ (taxa_mem_clusters r)))
    rw [lowerCount_node hT hsub hh, upperCount_eq_upperOf hh hl, upperCount_eq_upperOf hh hr]

-- **Wu's Lemma 3.1**, numbers of coalescences: on every branch, `c_b(h) = c_b(ch)` for the
-- compact history `ch` of `h`.
theorem coalCount_eq_coalOf (hT : T.shape.leaves.Nodup) {g : PlaneTree α} {h : History α s}
    (hh : h ∈ histories T pop g) {b : Finset (Fin s)} (hb : b ∈ T.clusters) :
    coalCount b h = coalOf T pop g (compact T pop h) b := by
  have e := coalCount_add_upperCount b hh
  rw [coalOf, ← lowerCount_eq_lowerOf hT hh hb, ← upperCount_eq_upperOf hh hb]
  omega

/-! ### The coalescent coefficient by a recurrence over the gene tree -/

/-- The numbers of coalescences `c_b(ch)` on the branches of `T` given by the compact history
`ch` (Wu's `c(ch)`), as a function of the branch's cluster that vanishes off them. -/
def coalCounts (T : SpeciesTree s) (pop : α → Fin s) (g : PlaneTree α)
    (ch : Finset (Fin s) → ℕ) : Finset (Fin s) → ℕ :=
  fun b => if b ∈ T.clusters then coalOf T pop g ch b else 0

/-- Wu's **restricted coalescent coefficient** `C₂(g, b, n)` (2016, Section 3.2), defined by the
recurrence of his eqs. (8)–(9) over the nodes of the gene tree `g`. The counts `n` are a function
on all sets of species: on the branches of `T` (its clusters) they are the numbers of
coalescences, and they must vanish on the other sets, as `coalCounts` does. For such `n`, the
coefficient is the sum of `∏_x ∏_{y ∈ C_x(h)} 1 / n_y(h)` over the histories of `g` whose root
sits on the branch `b` and with `n x` coalescences on each branch `x`; for `n` nonzero on a set
that is not a branch it is `0` (`restrictedCoeff_eq_sum`,
`restrictedCoeff_eq_zero_of_notMem_clusters`). A sampled lineage contributes `1` at
the bottom of the leaf branch of its species, with no coalescence. At a coalescence on a branch
`b` of `T` with `n b ≥ 1`, the counts `n'` of `n` less this coalescence are split as
`n₁ + (n' - n₁)` with `n₁ ≤ n'` between the two subtrees, whose roots sit on branches `b₁, b₂`
on or below `b`, and the sum of the products of their coefficients is divided by
`n b = n_x(h)`. -/
noncomputable def restrictedCoeff (T : SpeciesTree s) (pop : α → Fin s) :
    PlaneTree α → Finset (Fin s) → (Finset (Fin s) → ℕ) → ℝ
  | .leaf a, b, n => if pop a ∈ T.taxa ∧ b = {pop a} ∧ n = 0 then 1 else 0
  | .node l r, b, n =>
    if b ∈ T.clusters ∧ 1 ≤ n b then
      ((n b : ℕ) : ℝ)⁻¹ *
        ∑ n₁ ∈ Fintype.piFinset fun x => range (Function.update n b (n b - 1) x + 1),
          ∑ b₁ ∈ T.clusters.filter (· ⊆ b), ∑ b₂ ∈ T.clusters.filter (· ⊆ b),
            restrictedCoeff T pop l b₁ n₁ *
              restrictedCoeff T pop r b₂ (Function.update n b (n b - 1) - n₁)
    else 0

private theorem prod_invCoalProd_node {c : Finset (Fin s)} (hc : c ∈ T.clusters)
    (l r : History α s) :
    ∏ b ∈ T.clusters, invCoalProd b (.node c l r) =
      ((coalCount c (.node c l r) : ℕ) : ℝ)⁻¹ * (∏ b ∈ T.clusters, invCoalProd b l) *
        ∏ b ∈ T.clusters, invCoalProd b r := by
  simp only [invCoalProd, prod_mul_distrib, prod_ite_eq, ite_eq_left hc]

private theorem coalCount_eq_zero_of_not_mem {b : Finset (Fin s)} (hb : b ∉ T.clusters) :
    ∀ {g : PlaneTree α} {h : History α s}, h ∈ histories T pop g → coalCount b h = 0
  | .leaf _, _, hh => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    rfl
  | .node _ _, _, hh => by
    obtain ⟨c, hl, hr, hc, hhl, hhr, -, -, rfl⟩ := mem_histories_node.1 hh
    have hcb : c ≠ b := fun h => hb (h ▸ hc)
    simp only [coalCount, hcb, ite_false, coalCount_eq_zero_of_not_mem hb hhl,
      coalCount_eq_zero_of_not_mem hb hhr]

private theorem loc_node (b : Finset (Fin s)) (l r : History α s) :
    loc pop (.node b l r) = b :=
  rfl

/-- A sum over the histories of a coalescence, as a sum over the branch of the coalescence and
the histories of its two subtrees. -/
private theorem sum_histories_node {M : Type*} [AddCommMonoid M] (gl gr : PlaneTree α)
    (F : History α s → M) :
    ∑ h ∈ histories T pop (.node gl gr), F h =
      ∑ c ∈ T.clusters, ∑ hl ∈ histories T pop gl, ∑ hr ∈ histories T pop gr,
        if loc pop hl ⊆ c ∧ loc pop hr ⊆ c then F (.node c hl hr) else 0 := by
  simp only [histories, sum_map, sum_filter, sum_product]
  rfl

/-- Splitting the coalescence counts `m` between two subtrees, with given roots and counts. -/
private theorem sum_split {β δ : Type*} [DecidableEq β] [DecidableEq δ] [Sub δ]
    (P : Finset δ) (B : Finset β) (m : δ) (x₁ x₂ : β) (y₁ y₂ : δ) (A C : ℝ) :
    ∑ n₁ ∈ P, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
      (if x₁ = b₁ ∧ y₁ = n₁ then A else 0) * (if x₂ = b₂ ∧ y₂ = m - n₁ then C else 0) =
      if x₁ ∈ B ∧ x₂ ∈ B ∧ y₁ ∈ P ∧ y₂ = m - y₁ then A * C else 0 := by
  have h1 : ∀ n₁ b₁, ∑ b₂ ∈ B,
      (if x₁ = b₁ ∧ y₁ = n₁ then A else 0) * (if x₂ = b₂ ∧ y₂ = m - n₁ then C else 0) =
      (if x₁ = b₁ ∧ y₁ = n₁ then A else 0) * (if x₂ ∈ B ∧ y₂ = m - n₁ then C else 0) := by
    intro n₁ b₁
    rw [← mul_sum]
    congr 1
    simp only [ite_and, sum_ite_eq]
  have h2 : ∀ n₁, ∑ b₁ ∈ B,
      (if x₁ = b₁ ∧ y₁ = n₁ then A else 0) * (if x₂ ∈ B ∧ y₂ = m - n₁ then C else 0) =
      if y₁ = n₁ then (if x₁ ∈ B then A else 0) * (if x₂ ∈ B ∧ y₂ = m - y₁ then C else 0)
        else 0 := by
    intro n₁
    rw [← sum_mul]
    by_cases hy : y₁ = n₁
    · subst hy
      simp only [ite_and, sum_ite_eq, ite_true]
    · simp [hy]
  simp only [h1, h2, sum_ite_eq]
  by_cases hx₁ : x₁ ∈ B <;> by_cases hx₂ : x₂ ∈ B <;> by_cases hy : y₁ ∈ P <;>
    by_cases hm : y₂ = m - y₁ <;> simp [hx₁, hx₂, hy, hm]

-- **Wu's recurrence (8)–(9)** for the restricted coalescent coefficient: `restrictedCoeff g b n`
-- is the sum, over the histories of `g` whose root sits on `b` and with `coalCount x h = n x` for
-- every set `x` of species, of `∏_x ∏_{y ∈ C_x(h)} 1 / n_y(h)`. As `coalCount x h = 0` when `x` is
-- not a branch, only the `n` that vanish off the branches of `T` have histories.
theorem restrictedCoeff_eq_sum : ∀ (g : PlaneTree α) (b : Finset (Fin s))
    (n : Finset (Fin s) → ℕ), restrictedCoeff T pop g b n =
      ∑ h ∈ (histories T pop g).filter (fun h => loc pop h = b ∧ (fun x => coalCount x h) = n),
        ∏ x ∈ T.clusters, invCoalProd x h
  | .leaf a, b, n => by
    have h0 : (fun x : Finset (Fin s) => coalCount x (.leaf a : History α s)) = 0 := rfl
    simp only [restrictedCoeff, histories]
    by_cases ha : pop a ∈ T.taxa
    · simp only [ha, true_and, ite_true, filter_singleton, loc, h0]
      by_cases hb : b = {pop a} <;> by_cases hn : n = 0
      · simp [hb, hn, invCoalProd]
      · simp [hb, hn, Ne.symm hn]
      · simp [hb, Ne.symm hb]
      · simp [hb, Ne.symm hb]
    · simp [ha]
  | .node gl gr, b, n => by
    set n' := Function.update n b (n b - 1) with hn'
    set B := T.clusters.filter (· ⊆ b) with hB
    set PF := Fintype.piFinset fun x => range (n' x + 1) with hPF
    -- the coalescence counts of a coalescence on `b` and of its two subtrees
    have hcv : ∀ hl hr : History α s, (fun x => coalCount x (.node b hl hr)) = n ↔
        1 ≤ n b ∧ (fun x => coalCount x hl) + (fun x => coalCount x hr) = n' := by
      intro hl hr
      constructor
      · intro h
        have hb' : coalCount b (.node b hl hr) = n b := congrFun h b
        simp only [coalCount, ite_true] at hb'
        refine ⟨by omega, funext fun x => ?_⟩
        have hx : coalCount x (.node b hl hr) = n x := congrFun h x
        simp only [coalCount] at hx
        simp only [Pi.add_apply, hn', Function.update_apply]
        by_cases hxb : x = b
        · subst hxb
          simp only [ite_true] at hx ⊢
          omega
        · simp only [Ne.symm hxb, hxb, ite_false] at hx ⊢
          omega
      · rintro ⟨h1, h2⟩
        funext x
        have hx := congrFun h2 x
        simp only [Pi.add_apply, hn', Function.update_apply] at hx
        simp only [coalCount]
        by_cases hxb : x = b
        · subst hxb
          simp only [ite_true] at hx ⊢
          omega
        · simp only [Ne.symm hxb, hxb, ite_false] at hx ⊢
          omega
    -- the right side as a sum over pairs of histories of the two subtrees
    have hR : ∑ h ∈ (histories T pop (.node gl gr)).filter
        (fun h => loc pop h = b ∧ (fun x => coalCount x h) = n),
          ∏ x ∈ T.clusters, invCoalProd x h =
        if b ∈ T.clusters then
          ∑ hl ∈ histories T pop gl, ∑ hr ∈ histories T pop gr,
            if loc pop hl ⊆ b ∧ loc pop hr ⊆ b ∧ (fun x => coalCount x (.node b hl hr)) = n then
              ∏ x ∈ T.clusters, invCoalProd x (.node b hl hr) else 0
        else 0 := by
      rw [sum_filter, sum_histories_node]
      by_cases hb : b ∈ T.clusters
      · rw [ite_eq_left hb, sum_eq_single_of_mem b hb]
        · refine sum_congr rfl fun hl _ => sum_congr rfl fun hr _ => ?_
          by_cases h1 : loc pop hl ⊆ b <;> by_cases h2 : loc pop hr ⊆ b <;>
            simp [h1, h2, loc_node]
        · intro c _ hcb
          refine sum_eq_zero fun hl _ => sum_eq_zero fun hr _ => ?_
          simp [loc_node, hcb]
      · rw [ite_eq_right hb]
        refine sum_eq_zero fun c hc => sum_eq_zero fun hl _ => sum_eq_zero fun hr _ => ?_
        have hcb : c ≠ b := fun h => hb (h ▸ hc)
        simp [loc_node, hcb]
    rw [hR]
    simp only [restrictedCoeff]
    rw [← hn', ← hB, ← hPF]
    by_cases hb : b ∈ T.clusters
    swap
    · simp [hb]
    by_cases hn : 1 ≤ n b
    swap
    · rw [ite_eq_right fun h => hn h.2, ite_eq_left hb]
      refine (sum_eq_zero fun hl _ => sum_eq_zero fun hr _ => ?_).symm
      rw [ite_eq_right fun h => hn ((hcv hl hr).1 h.2.2).1]
    rw [ite_eq_left ⟨hb, hn⟩, ite_eq_left hb]
    simp only [restrictedCoeff_eq_sum gl, restrictedCoeff_eq_sum gr, sum_filter, sum_mul_sum]
    simp_rw [sum_comm (s := B) (t := histories T pop gl),
      sum_comm (s := PF) (t := histories T pop gl), sum_comm (s := B) (t := histories T pop gr),
      sum_comm (s := PF) (t := histories T pop gr)]
    rw [mul_sum]
    refine sum_congr rfl fun hl hhl => ?_
    rw [mul_sum]
    refine sum_congr rfl fun hr hhr => ?_
    rw [sum_split]
    have hlB : loc pop hl ∈ B ↔ loc pop hl ⊆ b := by
      rw [hB, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨loc_mem_clusters hhl, h⟩⟩
    have hrB : loc pop hr ∈ B ↔ loc pop hr ⊆ b := by
      rw [hB, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨loc_mem_clusters hhr, h⟩⟩
    have hsplit : ((fun x => coalCount x hl) ∈ PF ∧
        (fun x => coalCount x hr) = n' - fun x => coalCount x hl) ↔
        (fun x => coalCount x hl) + (fun x => coalCount x hr) = n' := by
      rw [hPF, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩
        funext x
        have := mem_range.1 (h1 x)
        have h2x := congrFun h2 x
        simp only [Pi.sub_apply] at h2x
        simp only [Pi.add_apply]
        omega
      · intro h
        refine ⟨fun x => mem_range.2 ?_, funext fun x => ?_⟩
        · have := congrFun h x
          simp only [Pi.add_apply] at this
          omega
        · have := congrFun h x
          simp only [Pi.add_apply] at this
          simp only [Pi.sub_apply]
          omega
    by_cases hc : loc pop hl ⊆ b ∧ loc pop hr ⊆ b ∧
        (fun x => coalCount x hl) + (fun x => coalCount x hr) = n'
    · obtain ⟨h1, h2, h3⟩ := hc
      have hnb : coalCount b (.node b hl hr) = n b := congrFun ((hcv hl hr).2 ⟨hn, h3⟩) b
      rw [ite_eq_left ⟨hlB.2 h1, hrB.2 h2, hsplit.2 h3⟩,
        ite_eq_left ⟨h1, h2, (hcv hl hr).2 ⟨hn, h3⟩⟩, prod_invCoalProd_node hb, hnb, mul_assoc]
    · rw [ite_eq_right fun h => hc ⟨hlB.1 h.1, hrB.1 h.2.1, hsplit.1 h.2.2⟩,
        ite_eq_right fun h => hc ⟨h.1, h.2.1, ((hcv hl hr).1 h.2.2).2⟩, mul_zero]

-- The restricted coalescent coefficient vanishes for counts that are nonzero on a set of species
-- that is not a branch of `T`.
theorem restrictedCoeff_eq_zero_of_notMem_clusters (g : PlaneTree α) (b : Finset (Fin s))
    {n : Finset (Fin s) → ℕ} {x : Finset (Fin s)} (hx : x ∉ T.clusters) (hn : n x ≠ 0) :
    restrictedCoeff T pop g b n = 0 := by
  rw [restrictedCoeff_eq_sum]
  refine sum_eq_zero fun h hh => absurd ?_ hn
  obtain ⟨hh, -, hcv⟩ := mem_filter.1 hh
  rw [← hcv]
  exact coalCount_eq_zero_of_not_mem hx hh

/-- The numbers of coalescences on the branches determine the upper lineage counts at the top of
every vertex, by induction from the leaves. -/
private theorem upperCount_congr (hT : T.shape.leaves.Nodup) {g : PlaneTree α}
    {h h' : History α s} (hh : h ∈ histories T pop g) (hh' : h' ∈ histories T pop g)
    (hc : ∀ b ∈ T.clusters, coalCount b h = coalCount b h') :
    ∀ S : SpeciesTree s, IsSub S T → upperCount pop S.taxa h = upperCount pop S.taxa h'
  | .leaf i, hS => by
    have hmem : ({i} : Finset (Fin s)) ∈ T.clusters := hS.clusters_subset (mem_singleton_self _)
    have hno : ∀ c ∈ T.clusters, ¬ c ⊂ {i} := fun c hc hci =>
      (nonempty_of_mem_clusters hc).ne_empty (ssubset_singleton_iff.1 hci)
    have e := coalCount_add_upperCount (pop := pop) {i} hh
    have e' := coalCount_add_upperCount (pop := pop) {i} hh'
    rw [lowerCount_eq_sampleCount hno hh] at e
    rw [lowerCount_eq_sampleCount hno hh'] at e'
    have := hc _ hmem
    simp only [SpeciesTree.taxa]
    omega
  | .node l r t, hS => by
    have hmem : l.taxa ∪ r.taxa ∈ T.clusters := hS.clusters_subset (mem_insert_self _ _)
    have e := coalCount_add_upperCount (pop := pop) (l.taxa ∪ r.taxa) hh
    have e' := coalCount_add_upperCount (pop := pop) (l.taxa ∪ r.taxa) hh'
    rw [lowerCount_node hT hS hh] at e
    rw [lowerCount_node hT hS hh'] at e'
    have hl := upperCount_congr hT hh hh' hc l ((IsSub.left r t (.refl l)).trans hS)
    have hr := upperCount_congr hT hh hh' hc r ((IsSub.right l t (.refl r)).trans hS)
    have := hc _ hmem
    simp only [SpeciesTree.taxa]
    omega

-- Conversely, two histories of `g` with the same numbers of coalescences on every branch have the
-- same compact history.
theorem compact_eq_of_coalCount_eq (hT : T.shape.leaves.Nodup) {g : PlaneTree α}
    {h h' : History α s} (hh : h ∈ histories T pop g) (hh' : h' ∈ histories T pop g)
    (hc : ∀ b ∈ T.clusters, coalCount b h = coalCount b h') :
    compact T pop h = compact T pop h' := by
  funext b
  simp only [compact]
  split_ifs with hb
  · obtain ⟨hsub, htaxa⟩ := subtreeOf_spec hT (mem_of_mem_erase hb)
    rw [← htaxa]
    exact upperCount_congr hT hh hh' hc _ hsub
  · rfl

-- **Wu's eqs. (6)–(9)**: the coalescent coefficient of a compact history `ch` is
-- `∏_b c_b(ch)!` times the sum over the branches `b` of the restricted coefficients
-- `C₂(g, b, c(ch))`, computed by the recurrence over the nodes of `g`.
theorem coalescentCoeff_eq_sum_restrictedCoeff (hT : T.shape.leaves.Nodup) {g : PlaneTree α}
    {ch : Finset (Fin s) → ℕ} (hch : ch ∈ compactHistories T pop g) :
    coalescentCoeff T pop g ch = (∏ b ∈ T.clusters, ((coalOf T pop g ch b).factorial : ℝ)) *
      ∑ b ∈ T.clusters, restrictedCoeff T pop g b (coalCounts T pop g ch) := by
  rw [coalescentCoeff]
  congr 1
  obtain ⟨h₀, hh₀, rfl⟩ := mem_image.1 hch
  have hcv : ∀ h ∈ histories T pop g,
      (fun x => coalCount x h) = coalCounts T pop g (compact T pop h) := by
    intro h hh
    funext x
    simp only [coalCounts]
    split_ifs with hx
    · exact coalCount_eq_coalOf hT hh hx
    · exact coalCount_eq_zero_of_not_mem hx hh
  have hfib : (histories T pop g).filter (compact T pop · = compact T pop h₀) =
      (histories T pop g).filter
        (fun h => (fun x => coalCount x h) = coalCounts T pop g (compact T pop h₀)) := by
    refine filter_congr fun h hh => ⟨fun e => by rw [hcv h hh, e], fun e => ?_⟩
    refine compact_eq_of_coalCount_eq hT hh hh₀ fun b _ => ?_
    exact congrFun (e.trans (hcv h₀ hh₀).symm) b
  rw [hfib]
  simp only [restrictedCoeff_eq_sum]
  rw [← sum_fiberwise_of_maps_to (g := loc pop) (t := T.clusters)
    (fun h hh => loc_mem_clusters (mem_filter.1 hh).1)]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]
  exact sum_congr (filter_congr fun h _ => And.comm) fun _ _ => rfl

private theorem pop_mem_loc : ∀ {g : PlaneTree α} {h : History α s}, h ∈ histories T pop g →
    ∀ a ∈ g.leaves, pop a ∈ loc pop h
  | .leaf _, _, hh, a, ha => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    rw [PlaneTree.leaves, Multiset.mem_singleton] at ha
    rw [ha]
    exact mem_singleton_self _
  | .node _ _, _, hh, a, ha => by
    obtain ⟨c, hl, hr, -, hhl, hhr, hlc, hrc, rfl⟩ := mem_histories_node.1 hh
    rw [PlaneTree.leaves, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact hlc (pop_mem_loc hhl a ha)
    · exact hrc (pop_mem_loc hhr a ha)

-- **Wu's eq. (7)**: when every species of `T` is sampled, every history of `g` has its root on
-- the root branch, and the sum over branches reduces to `C₂(g, root, c(ch))`.
theorem coalescentCoeff_eq_restrictedCoeff_taxa (hT : T.shape.leaves.Nodup) {g : PlaneTree α}
    (hg : ∀ i ∈ T.taxa, ∃ a ∈ g.leaves, pop a = i) {ch : Finset (Fin s) → ℕ}
    (hch : ch ∈ compactHistories T pop g) :
    coalescentCoeff T pop g ch = (∏ b ∈ T.clusters, ((coalOf T pop g ch b).factorial : ℝ)) *
      restrictedCoeff T pop g T.taxa (coalCounts T pop g ch) := by
  rw [coalescentCoeff_eq_sum_restrictedCoeff hT hch,
    sum_eq_single_of_mem T.taxa (taxa_mem_clusters T)]
  intro b _ hb
  rw [restrictedCoeff_eq_sum]
  refine sum_eq_zero fun h hh => absurd ?_ hb
  obtain ⟨hh, hloc, -⟩ := mem_filter.1 hh
  rw [← hloc]
  refine subset_antisymm (subset_taxa_of_mem_clusters (loc_mem_clusters hh)) fun i hi => ?_
  obtain ⟨a, ha, rfl⟩ := hg i hi
  exact pop_mem_loc hh a ha

/-! ### The number of compact histories -/

private theorem upperCount_le : ∀ {g : PlaneTree α} {h : History α s},
    h ∈ histories T pop g → ∀ b, upperCount pop b h ≤ Multiset.card g.leaves
  | .leaf _, _, hh, b => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    simp only [upperCount, PlaneTree.leaves, Multiset.card_singleton]
    split_ifs <;> omega
  | .node gl _, _, hh, b => by
    obtain ⟨c, hl, hr, -, hhl, hhr, -, -, rfl⟩ := mem_histories_node.1 hh
    have hpos := Multiset.card_pos.2 (PlaneTree.leaves_ne_zero gl)
    have h1 := upperCount_le hhl b
    have h2 := upperCount_le hhr b
    simp only [upperCount, PlaneTree.leaves, Multiset.card_add]
    split_ifs <;> omega

/-- A branch carries a lineage of a history at its top exactly when some sampled lineage comes
from a species below it. -/
private theorem upperCount_eq_zero_iff : ∀ {g : PlaneTree α} {h : History α s},
    h ∈ histories T pop g → ∀ b, (upperCount pop b h = 0 ↔ sampleCount pop g b = 0)
  | .leaf a, _, hh, b => by
    obtain ⟨-, rfl⟩ := mem_histories_leaf.1 hh
    by_cases ha : pop a ∈ b <;>
      simp [upperCount, sampleCount, PlaneTree.leaves, ha, Multiset.countP_eq_card_filter,
        Multiset.filter_singleton]
  | .node gl gr, _, hh, b => by
    obtain ⟨c, hl, hr, -, hhl, hhr, hlc, -, rfl⟩ := mem_histories_node.1 hh
    have el := upperCount_eq_zero_iff hhl b
    have er := upperCount_eq_zero_iff hhr b
    simp only [sampleCount] at el er
    simp only [upperCount, sampleCount, PlaneTree.leaves, Multiset.countP_add]
    by_cases hcb : c ⊆ b
    · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (PlaneTree.leaves_ne_zero gl)
      have hpos : 0 < Multiset.countP (fun a => pop a ∈ b) gl.leaves :=
        Multiset.countP_pos.2 ⟨a, ha, hcb (hlc (pop_mem_loc hhl a ha))⟩
      simp only [hcb, ite_true, one_ne_zero, false_iff]
      omega
    · simp only [hcb, ite_false, Nat.add_eq_zero_iff, el, er]

-- **Wu's count of compact histories** (Section 3.4): at most `n^(m - 1)` for a gene tree on `n`
-- sampled lineages and a species tree with `m` branches, polynomially many in `n` for a fixed
-- species tree. On each non-root branch the upper lineage count is `0` on every history, when no
-- sampled lineage comes from below the branch, and lies in `[1, n]` on every history otherwise.
theorem card_compactHistories_le (g : PlaneTree α) :
    (compactHistories T pop g).card ≤ Multiset.card g.leaves ^ (T.clusters.card - 1) := by
  set N := Multiset.card g.leaves
  set E := T.clusters.erase T.taxa
  have hN : 1 ≤ N := Multiset.card_pos.2 (PlaneTree.leaves_ne_zero g)
  have hE : E.card = T.clusters.card - 1 := card_erase_of_mem (taxa_mem_clusters T)
  have hle : ∀ ch ∈ compactHistories T pop g, ∀ b, ch b ≤ N := by
    intro ch hch b
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hch
    simp only [compact]
    split_ifs
    · exact upperCount_le hh b
    · exact Nat.zero_le _
  have hzero : ∀ ch ∈ compactHistories T pop g, ∀ b ∉ E, ch b = 0 := by
    intro ch hch b hb
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hch
    simp only [compact, E] at hb ⊢
    rw [ite_eq_right hb]
  have hpos : ∀ ch ∈ compactHistories T pop g, ∀ b ∈ E,
      (ch b = 0 ↔ sampleCount pop g b = 0) := by
    intro ch hch b hb
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hch
    simp only [compact]
    rw [ite_eq_left hb]
    exact upperCount_eq_zero_iff hh b
  calc (compactHistories T pop g).card ≤ (univ : Finset (E → Fin N)).card := by
        refine card_le_card_of_injOn (fun ch x => ⟨min (ch x - 1) (N - 1), by omega⟩)
          (fun _ _ => by simp) fun ch₁ h₁ ch₂ h₂ he => ?_
        funext b
        by_cases hb : b ∈ E
        · have h₃ := congrFun he ⟨b, hb⟩
          simp only [Fin.mk.injEq] at h₃
          have e₁ := hle ch₁ (mem_coe.1 h₁) b
          have e₂ := hle ch₂ (mem_coe.1 h₂) b
          have z₁ := hpos ch₁ (mem_coe.1 h₁) b hb
          have z₂ := hpos ch₂ (mem_coe.1 h₂) b hb
          by_cases hs : sampleCount pop g b = 0
          · rw [z₁.2 hs, z₂.2 hs]
          · have n₁ : ch₁ b ≠ 0 := fun h => hs (z₁.1 h)
            have n₂ : ch₂ b ≠ 0 := fun h => hs (z₂.1 h)
            omega
        · rw [hzero ch₁ (mem_coe.1 h₁) b hb, hzero ch₂ (mem_coe.1 h₂) b hb]
    _ = N ^ (T.clusters.card - 1) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hE]

/-! ### Regrouping the coalescent-history sum -/

-- **Wu's eq. (5)**: the coalescent-history sum, regrouped by compact histories.
theorem sum_historyTerm_eq_sum_compactHistories (hT : T.shape.leaves.Nodup)
    (leafLength : Fin s → ℝ) (g : PlaneTree α) :
    ∑ h ∈ histories T pop g, historyTerm T leafLength pop h =
      ∑ ch ∈ compactHistories T pop g,
        (∏ b ∈ T.clusters, branchProb T leafLength b (lowerOf T pop g ch b) (upperOf T ch b) /
          (numMergeSeqs (lowerOf T pop g ch b) (upperOf T ch b) : ℝ)) *
          coalescentCoeff T pop g ch := by
  rw [← sum_fiberwise_of_maps_to (t := compactHistories T pop g) (g := compact T pop)
    (fun h hh => mem_image_of_mem _ hh)]
  refine sum_congr rfl fun ch _ => ?_
  rw [coalescentCoeff, mul_sum, mul_sum]
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨hmem, rfl⟩ := mem_filter.1 hh
  rw [historyTerm, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun b hb => ?_
  rw [lowerCount_eq_lowerOf hT hmem hb, upperCount_eq_upperOf hmem hb, mergeWeight,
    coalCount_eq_coalOf hT hmem hb]
  ring

/-- **Regrouping the coalescent-history sum by compact histories** (Wu 2016, Lemma 3.1, eqs. (5)–(9)
and the count of compact histories in Section 3.4). Let `T` be a rooted binary species tree in
which each species labels at most one leaf, with the branch lengths
`λ_b = branchLength T leafLength b` (branches are named by their clusters `b`), and `g` a rooted
binary gene tree on `n` sampled lineages, the lineage `a` coming from the species `pop a`. For the
coalescent histories `h` of `g` (`histories`) and their compact histories `ch` (`compact`,
`compactHistories`):

1. A compact history determines the lineage counts: on every branch `b`, the lower and upper
   lineage counts and the number of coalescences of `h` are `u_b(ch)`, `v_b(ch)` and
   `c_b(ch) = u_b(ch) - v_b(ch)` for its compact history `ch` (`lowerOf`, `upperOf`, `coalOf`: the
   sample size on a leaf branch, the sum of the two daughters' upper counts on an internal
   branch, and `1` at the top of the root branch).
2. The coalescent-history sum equals the sum over compact histories:
   `∑_h ∏_b (w_b(h) / d_b(h)) p_{u_b(h) v_b(h)}(λ_b)` is
   `∑_{ch} (∏_b p_{u_b(ch) v_b(ch)}(λ_b) / d_b(ch)) C(ch)`,
   with the products over the branches of `T` and the coalescent coefficient
   `C(ch) = ∏_b c_b(ch)! ∑_{h ∈ H(ch)} ∏_b ∏_{x ∈ C_b(h)} 1 / n_x(h)` (`coalescentCoeff`).
3. The coalescent coefficient is computed by Wu's recurrence over the nodes of `g`:
   `C(ch) = ∏_b c_b(ch)! ∑_b C₂(g, b, c(ch))` (`restrictedCoeff`, `coalCounts`).
4. There are at most `n^(m - 1)` compact histories, `m` the number of branches of `T`.

The left side of 2 is the right side of Wu's eq. (1) (`historyTerm`), with Tavaré's closed form
in the factors `p_{uv}` (`branchProb`); the statements hold for all real branch lengths. That this
sum is the probability of the gene tree topology `g` under the multispecies coalescent (Degnan
and Salter 2005 for one gene per species; Wu 2016, eq. (1), for several) is not derived here, and
neither is the running time of Wu's algorithm: 4 bounds the number of compact histories, not the
cost of enumerating them or of evaluating their coefficients. -/
theorem sum_histories_eq_sum_compactHistories (hT : T.shape.leaves.Nodup)
    (leafLength : Fin s → ℝ) (pop : α → Fin s) (g : PlaneTree α) :
    (∀ h ∈ histories T pop g, ∀ b ∈ T.clusters,
      lowerCount pop b h = lowerOf T pop g (compact T pop h) b ∧
        upperCount pop b h = upperOf T (compact T pop h) b ∧
        coalCount b h = coalOf T pop g (compact T pop h) b) ∧
    ∑ h ∈ histories T pop g, historyTerm T leafLength pop h =
      ∑ ch ∈ compactHistories T pop g,
        (∏ b ∈ T.clusters, branchProb T leafLength b (lowerOf T pop g ch b) (upperOf T ch b) /
          (numMergeSeqs (lowerOf T pop g ch b) (upperOf T ch b) : ℝ)) *
          coalescentCoeff T pop g ch ∧
    (∀ ch ∈ compactHistories T pop g, coalescentCoeff T pop g ch =
      (∏ b ∈ T.clusters, ((coalOf T pop g ch b).factorial : ℝ)) *
        ∑ b ∈ T.clusters, restrictedCoeff T pop g b (coalCounts T pop g ch)) ∧
    (compactHistories T pop g).card ≤ Multiset.card g.leaves ^ (T.clusters.card - 1) :=
  ⟨fun _ hh _ hb => ⟨lowerCount_eq_lowerOf hT hh hb, upperCount_eq_upperOf hh hb,
    coalCount_eq_coalOf hT hh hb⟩, sum_historyTerm_eq_sum_compactHistories hT leafLength g,
    fun _ hch => coalescentCoeff_eq_sum_restrictedCoeff hT hch, card_compactHistories_le g⟩

end Domains.Biology.PopulationGenetics.CompactCoalescentHistories
