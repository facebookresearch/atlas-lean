/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiple consensus trees by the generalized score

A profile is a family of unrooted binary phylogenetic trees on one taxon set `X`, read through
their splits seen from a reference taxon `a` (`clusterSet` of
`CSLibExt/Bioinformatics/Phylogenetics/Splits.lean`). A split comes from an internal edge when
it is neither a singleton nor the set of all taxa but `a` (`internalSplits`). The `support` of a
split in a sub-profile counts its trees having that split, the `majoritySplits` of a sub-profile
are the internal splits of support more than half its size, and `consensusWeight` sums their
supports: the weight of the majority-rule consensus tree. The `generalizedScore` of a partition
of the profile (a `Finpartition` of the index set) sums, over its classes, the class size times
that weight.

Following Guénoche (2013):

* `generalizedScore_values`: the one-class score is the number of trees times the weight of the
  whole profile's consensus, and the score of the partition into singletons is the total number
  of internal splits, which is the number of trees times `n - 3`;
* `generalizedScore_pair`: for two trees sharing `k` internal splits the one-class score is `4k`
  and the singleton score is `n₁ + n₂`, so one class wins exactly when `4k > n₁ + n₂`.

## Implementation notes

The majority-rule consensus tree of a sub-profile is not built here: its weight depends only on
the majority splits and their supports, and that such splits are the splits of a single tree is
`Cslib.Bioinformatics.Phylogenetics.Splits.exists_tree_majoritySplits_subset`, the declaration of
the page this module states. `majoritySplits` here takes a sub-profile as a `Finset` of indices,
where that file's `majoritySplits` takes a whole indexed family; the two agree on a full profile.

The trees of `UnrootedBinaryTree` are binary, hence fully resolved, so each has exactly `n - 3`
internal splits (`card_internalSplits_add_three`) and the source's general bound `Σ nᵢ ≤ m(n-3)`
holds with equality.

The source's Proposition 1 is stated correctly but its proof writes `W¹ = 2k`, where its own
Definition 1 gives `W¹ = m · W_π(C) = 2 · 2k = 4k` for two trees. With `4k`, as here, one class
wins exactly when `k > (n₁ + n₂)/4`, which for two fully resolved trees is more than half their
internal splits, the conclusion the source states; with the `2k` of that proof it would take all
of them.

## References

* A. Guénoche, *Multiple consensus trees: a method to separate divergent genes*, BMC
  Bioinformatics 14 (2013), 46, Background, Definition 1 and Proposition 1.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.MultipleConsensusTrees

open Finset
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type*} [DecidableEq ι]

-- The trivial clusters seen from `a`: the singletons and the set of all other taxa. They belong
-- to every tree, so they are the clusters of no internal edge.
def trivialClusters (a : X) : Finset (Finset X) :=
  insert (univ.erase a) ((univ.erase a).image ({·}))

/-- **Tree profiles: the internal splits of a tree.** The splits of an unrooted binary phylogenetic
tree on the taxa `X`, seen from a reference taxon `a`, that come from an internal edge: the clusters
away from `a` other than the singletons and the set of all taxa but `a`.

Source: introduced here, for the bipartitions given by the internal edges of a tree in A. Guénoche,
"Multiple consensus trees: a method to separate divergent genes", BMC Bioinformatics 14 (2013), 46,
Background. -/
noncomputable def internalSplits (T : UnrootedBinaryTree X) (a : X) : Finset (Finset X) :=
  clusterSet T a \ trivialClusters a

/-- **Tree profiles: the support of a split.** Let `T` be a profile of unrooted binary phylogenetic
trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a reference
taxon `a`. The support of a split in a sub-profile, a finite set of indices, is the number of its
trees having that split.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Background, where it is the number of trees of the profile containing
the bipartition. -/
noncomputable def support (T : ι → UnrootedBinaryTree X) (a : X) (s : Finset ι)
    (A : Finset X) : ℕ :=
  (s.filter fun i => A ∈ clusterSet (T i) a).card

/-- **Tree profiles: the majority splits of a sub-profile.** Let `T` be a profile of unrooted binary
phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a
reference taxon `a`. The majority splits of a sub-profile are the internal splits of its trees whose
support is more than half the number of its trees.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Background, where a bipartition is a majority bipartition when its
support exceeds half the size of the profile, and the majority-rule consensus tree consists of the
majority bipartitions. -/
noncomputable def majoritySplits (T : ι → UnrootedBinaryTree X) (a : X) (s : Finset ι) :
    Finset (Finset X) :=
  (s.biUnion fun i => internalSplits (T i) a).filter fun A => s.card < 2 * support T a s A

/-- **Tree profiles: the weight of the majority consensus tree of a sub-profile.** Let `T` be a
profile of unrooted binary phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its
set of splits seen from a reference taxon `a`. The weight of the majority-rule consensus tree of a
sub-profile is the sum of the supports of its majority splits.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Background, the weight `W_π(C)` of the consensus tree. -/
noncomputable def consensusWeight (T : ι → UnrootedBinaryTree X) (a : X) (s : Finset ι) : ℕ :=
  ∑ A ∈ majoritySplits T a s, support T a s A

/-- **Tree profiles: the generalized score of a partition.** Let `T` be a profile of unrooted binary
phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a
reference taxon `a`, and let the profile be partitioned into classes. The generalized score of the
partition is the sum over its classes of the number of trees in the class times the weight of the
majority consensus tree of that class.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Definition 1. -/
noncomputable def generalizedScore [Fintype ι] (T : ι → UnrootedBinaryTree X) (a : X)
    (P : Finpartition (univ : Finset ι)) : ℕ :=
  ∑ s ∈ P.parts, s.card * consensusWeight T a s

/-! ### Basic properties -/

omit [DecidableEq ι] in
theorem mem_majoritySplits_iff {T : ι → UnrootedBinaryTree X} {a : X} {s : Finset ι}
    {A : Finset X} :
    A ∈ majoritySplits T a s ↔
      (∃ i ∈ s, A ∈ internalSplits (T i) a) ∧ s.card < 2 * support T a s A := by
  simp [majoritySplits, Finset.mem_filter, Finset.mem_biUnion]

omit [DecidableEq ι] in
theorem support_le_card {T : ι → UnrootedBinaryTree X} {a : X} {s : Finset ι} {A : Finset X} :
    support T a s A ≤ s.card :=
  Finset.card_filter_le _ _

-- The number of internal splits of an unrooted binary tree on `n` taxa is `n - 3`.
theorem card_internalSplits_add_three (T : UnrootedBinaryTree X) (a : X)
    (h : 3 ≤ Fintype.card X) : (internalSplits T a).card + 3 = Fintype.card X := by
  classical
  have hS : (univ.erase a).card = Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hGcard : (trivialClusters a).card = Fintype.card X := by
    rw [trivialClusters, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      Finset.singleton_injective, hS]
    · omega
    · intro hm
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
      have := congrArg Finset.card hx
      rw [Finset.card_singleton, hS] at this
      omega
  have hsub : trivialClusters a ⊆ clusterSet T a := by
    intro C hC
    have hH := isBinaryHierarchy_clusterSet T a
    rw [trivialClusters, Finset.mem_insert, Finset.mem_image] at hC
    rcases hC with rfl | ⟨x, hx, rfl⟩
    · exact hH.1
    · exact hH.2.2.1 x hx
  have h1 := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet T a)
  rw [internalSplits, Finset.card_sdiff_of_subset hsub, hGcard]
  have h2 := Finset.card_le_card hsub
  rw [hGcard] at h2
  rw [hS] at h1
  omega

/-! ### The single-class and atomic scores -/

-- In a one-tree profile every internal split is a majority split, with support `1`.
omit [DecidableEq ι] in
theorem majoritySplits_singleton (T : ι → UnrootedBinaryTree X) (a : X) (i : ι) :
    majoritySplits T a {i} = internalSplits (T i) a := by
  classical
  ext A
  rw [mem_majoritySplits_iff]
  constructor
  · rintro ⟨⟨j, hj, hA⟩, -⟩
    rwa [Finset.mem_singleton.1 hj] at hA
  · intro hA
    have hmem : A ∈ clusterSet (T i) a := (Finset.mem_sdiff.1 hA).1
    refine ⟨⟨i, Finset.mem_singleton_self i, hA⟩, ?_⟩
    have : support T a {i} A = 1 := by
      rw [support, Finset.filter_singleton, ite_eq_left hmem, Finset.card_singleton]
    rw [this, Finset.card_singleton]
    omega

omit [DecidableEq ι] in
theorem support_singleton_of_mem {T : ι → UnrootedBinaryTree X} {a : X} {i : ι} {A : Finset X}
    (hA : A ∈ internalSplits (T i) a) : support T a {i} A = 1 := by
  classical
  rw [support, Finset.filter_singleton, ite_eq_left (Finset.mem_sdiff.1 hA).1,
    Finset.card_singleton]

omit [DecidableEq ι] in
theorem consensusWeight_singleton (T : ι → UnrootedBinaryTree X) (a : X) (i : ι) :
    consensusWeight T a {i} = (internalSplits (T i) a).card := by
  rw [consensusWeight, majoritySplits_singleton]
  rw [Finset.sum_congr rfl fun A hA => support_singleton_of_mem hA]
  simp

theorem generalizedScore_top [Fintype ι] (T : ι → UnrootedBinaryTree X) (a : X)
    (h : (univ : Finset ι).Nonempty) :
    generalizedScore T a (Finpartition.indiscrete (Finset.nonempty_iff_ne_empty.1 h)) =
      Fintype.card ι * consensusWeight T a univ := by
  rw [generalizedScore, Finpartition.indiscrete_parts, Finset.sum_singleton, Finset.card_univ]

theorem generalizedScore_bot [Fintype ι] (T : ι → UnrootedBinaryTree X) (a : X) :
    generalizedScore T a ⊥ = ∑ i, (internalSplits (T i) a).card := by
  rw [generalizedScore, Finpartition.parts_bot]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, Finset.card_singleton, one_mul]
  exact consensusWeight_singleton T a i

/-! ### Two trees -/

theorem mem_internalSplits_iff {T : UnrootedBinaryTree X} {a : X} {A : Finset X} :
    A ∈ internalSplits T a ↔ A ∈ clusterSet T a ∧ A ∉ trivialClusters a :=
  Finset.mem_sdiff

-- In a two-tree profile the majority splits are the splits shared by both trees.
theorem majoritySplits_pair (T : Fin 2 → UnrootedBinaryTree X) (a : X) :
    majoritySplits T a univ = internalSplits (T 0) a ∩ internalSplits (T 1) a := by
  classical
  have hcard : (univ : Finset (Fin 2)).card = 2 := by simp
  ext A
  rw [mem_majoritySplits_iff, Finset.mem_inter, hcard]
  constructor
  · rintro ⟨⟨i, -, hA⟩, hs⟩
    have hA' : A ∉ trivialClusters a := (mem_internalSplits_iff.1 hA).2
    have h2 : 2 ≤ support T a univ A := by omega
    have hall : ∀ j : Fin 2, A ∈ clusterSet (T j) a := by
      intro j
      by_contra hj
      have hsub : (univ.filter fun i => A ∈ clusterSet (T i) a) ⊆ univ.erase j := by
        intro i hi
        rw [Finset.mem_erase]
        exact ⟨fun h => hj (h ▸ (Finset.mem_filter.1 hi).2), Finset.mem_univ i⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), hcard] at this
      rw [support] at h2
      omega
    exact ⟨mem_internalSplits_iff.2 ⟨hall 0, hA'⟩, mem_internalSplits_iff.2 ⟨hall 1, hA'⟩⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨0, Finset.mem_univ 0, h0⟩, ?_⟩
    have hfilter : (univ.filter fun i : Fin 2 => A ∈ clusterSet (T i) a) = univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i
      · exact (mem_internalSplits_iff.1 h0).1
      · exact (mem_internalSplits_iff.1 h1).1
    rw [support, hfilter, hcard]
    omega

theorem support_pair_of_mem {T : Fin 2 → UnrootedBinaryTree X} {a : X} {A : Finset X}
    (hA : A ∈ majoritySplits T a univ) : support T a univ A = 2 := by
  classical
  rw [majoritySplits_pair, Finset.mem_inter] at hA
  have hfilter : (univ.filter fun i : Fin 2 => A ∈ clusterSet (T i) a) = univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases i
    · exact (mem_internalSplits_iff.1 hA.1).1
    · exact (mem_internalSplits_iff.1 hA.2).1
  rw [support, hfilter]
  simp

theorem consensusWeight_pair (T : Fin 2 → UnrootedBinaryTree X) (a : X) :
    consensusWeight T a univ =
      2 * (internalSplits (T 0) a ∩ internalSplits (T 1) a).card := by
  rw [consensusWeight, Finset.sum_congr rfl fun A hA => support_pair_of_mem hA,
    majoritySplits_pair]
  simp [Finset.sum_const, mul_comm]

/-- **Tree profiles: the single-class and atomic scores.** Let `T` be a profile of unrooted binary
phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a
reference taxon `a`. The generalized score of the partition into one class is the number of trees
times the weight of the majority consensus tree of the whole profile. The generalized score of the
partition into singletons is the sum over the trees of their numbers of internal splits, which for
`n ≥ 3` taxa is the number of trees times `n - 3`.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Definition 1 and the text after it, where the single-class value
`W¹ = m W_π(C)` is the reference and the atomic value is `W^m = Σ nᵢ ≤ m(n - 3)`. -/
theorem generalizedScore_values [Fintype ι] (T : ι → UnrootedBinaryTree X) (a : X) :
    (∀ h : (univ : Finset ι).Nonempty,
        generalizedScore T a (Finpartition.indiscrete (Finset.nonempty_iff_ne_empty.1 h)) =
          Fintype.card ι * consensusWeight T a univ) ∧
      generalizedScore T a ⊥ = ∑ i, (internalSplits (T i) a).card ∧
      (3 ≤ Fintype.card X →
        generalizedScore T a ⊥ = Fintype.card ι * (Fintype.card X - 3)) := by
  refine ⟨fun h => generalizedScore_top T a h, generalizedScore_bot T a, fun hX => ?_⟩
  rw [generalizedScore_bot]
  have : ∀ i : ι, (internalSplits (T i) a).card = Fintype.card X - 3 := by
    intro i
    have := card_internalSplits_add_three (T i) a hX
    omega
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp [Finset.card_univ]

/-- **Tree profiles: a single consensus of two trees.** For a profile of two unrooted binary
phylogenetic trees on the taxa `X`, seen from a reference taxon `a`, and sharing `k` internal
splits, the generalized score of the partition into one class is `4k`, that of the partition into
singletons is the total number `n₁ + n₂` of their internal splits, and the single class scores
higher exactly when `4k > n₁ + n₂`. As both trees are binary, `n₁ = n₂`, so this says that they
share more than half of their internal splits.

Source's version: stated there for two trees with any numbers of internal edges; here both trees are
binary, hence fully resolved, which is the case the source singles out.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Proposition 1. -/
theorem generalizedScore_pair (T : Fin 2 → UnrootedBinaryTree X) (a : X)
    (h : (univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty) :
    generalizedScore T a (Finpartition.indiscrete (Finset.nonempty_iff_ne_empty.1 h)) =
        4 * (internalSplits (T 0) a ∩ internalSplits (T 1) a).card ∧
      generalizedScore T a ⊥ =
        (internalSplits (T 0) a).card + (internalSplits (T 1) a).card ∧
      (generalizedScore T a ⊥ <
          generalizedScore T a (Finpartition.indiscrete (Finset.nonempty_iff_ne_empty.1 h)) ↔
        (internalSplits (T 0) a).card + (internalSplits (T 1) a).card <
          4 * (internalSplits (T 0) a ∩ internalSplits (T 1) a).card) := by
  have hcard : Fintype.card (Fin 2) = 2 := by simp
  have htop : generalizedScore T a (Finpartition.indiscrete
      (Finset.nonempty_iff_ne_empty.1 h)) =
      4 * (internalSplits (T 0) a ∩ internalSplits (T 1) a).card := by
    rw [generalizedScore_top T a h, hcard, consensusWeight_pair]
    omega
  have hbot : generalizedScore T a ⊥ =
      (internalSplits (T 0) a).card + (internalSplits (T 1) a).card := by
    rw [generalizedScore_bot, Fin.sum_univ_two]
  exact ⟨htop, hbot, by rw [htop, hbot]⟩

end Domains.Biology.Phylogenetics.MultipleConsensusTrees
