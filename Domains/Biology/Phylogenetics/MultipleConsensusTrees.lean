/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiple consensus trees by the generalized score

A profile is a family of unrooted binary phylogenetic trees on one taxon set `X`, read through
their splits seen from a reference taxon `a` (`clusterSet`). The internal splits of a tree are its
clusters with at least two taxa other than the set of all taxa but `a`: those of its internal
edges, written with `internalClusters` of `Domains/Biology/Phylogenetics/RobinsonFouldsLCA.lean`.
The `splitSupport` of a split in a sub-profile counts its trees having that split, the
`majorityInternalSplits` of a sub-profile are the internal splits of support more than half its
size, and `consensusWeight` sums their supports: the weight of the majority-rule consensus tree. The
`generalizedScore` of a partition of the profile (a `Finpartition` of the index set) sums, over its
classes, the class size times that weight.

Following Guénoche (2013):

* `generalizedScore_values`: the one-class score is the number of trees times the weight of the
  whole profile's consensus, and the score of the partition into singletons is the total number
  of internal splits, which for $n \ge 3$ taxa is the number of trees times $n - 3$;
* `generalizedScore_pair`: for two trees sharing $k$ internal splits the one-class score is $4k$
  and the singleton score is $n_1 + n_2$, so one class wins exactly when $4k > n_1 + n_2$; for
  $n \ge 3$ taxa this says that the trees share more than half of their $n - 3$ internal splits.

## Implementation notes

The majority-rule consensus tree of a sub-profile is not built here: its weight depends only on
the majority splits and their supports. That the majority splits of a profile lie among the
clusters of one binary tree is
`Cslib.Bioinformatics.Phylogenetics.Splits.exists_tree_majoritySplits_subset`, the declaration of
the page "The majority-rule consensus tree", on which the page of this module depends; no
declaration here uses it. That file's `majoritySplits` takes a whole indexed family and keeps the
trivial clusters, the singletons and the set of all taxa but `a`, which every tree has; on a
nonempty profile it is `majorityInternalSplits` of the whole profile together with those trivial
clusters (`majoritySplits_eq_union`).

The trees of `UnrootedBinaryTree` are binary, hence fully resolved, so on $n \ge 3$ taxa each has
exactly $n - 3$ internal splits (`card_internalClusters_clusterSet_add_three`, from
`Cslib.Bioinformatics.Phylogenetics.Splits.card_clusterSet_sdiff_add_three`). The source's general
bound $\sum_i n_i \le m(n - 3)$ on the atomic score therefore holds here with equality, and that
equality is derived here.

The source's Proposition 1 is stated correctly, but its proof writes $W^1 = 2k$, where its own
Definition 1 gives $W^1 = m \cdot W_\pi(C) = 2 \cdot 2k = 4k$ for two trees. With $4k$, as here,
one class wins exactly when $k > (n_1 + n_2)/4$, which for two fully resolved trees is more than
half their internal splits, the conclusion the source states. With the $2k$ of that proof,
$2k > n_1 + n_2$ would never hold, since $k$ is at most $n_1$ and at most $n_2$.

## References

* A. Guénoche, *Multiple consensus trees: a method to separate divergent genes*, BMC
  Bioinformatics 14 (2013), 46, Background, Definition 1 and Proposition 1.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.MultipleConsensusTrees

open Finset
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters)

variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type*} [DecidableEq ι]

omit [Fintype X] in
private theorem mem_internalClusters_iff {L : Finset X} {H : Finset (Finset X)} {C : Finset X} :
    C ∈ internalClusters L H ↔ C ∈ H ∧ 2 ≤ C.card ∧ C ≠ L := by
  simp [internalClusters]

-- The internal splits of a tree seen from `a` are its clusters other than the set of all taxa but
-- `a` and the singletons.
theorem internalClusters_clusterSet (T : UnrootedBinaryTree X) (a : X) :
    internalClusters (univ.erase a) (clusterSet T a) =
      clusterSet T a \ insert (univ.erase a) ((univ.erase a).image ({·})) := by
  ext C
  rw [mem_internalClusters_iff, Finset.mem_sdiff]
  have hH := isBinaryHierarchy_clusterSet T a
  constructor
  · rintro ⟨hC, h2, hne⟩
    refine ⟨hC, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨hne, fun x _ hx => by rw [← hx, Finset.card_singleton] at h2; omega⟩
  · rintro ⟨hC, hnt⟩
    refine ⟨hC, ?_, fun h => hnt (by simp [h])⟩
    obtain ⟨hne, hsub⟩ := hH.2.1 C hC
    by_contra h2
    have h1 : C.card = 1 := by have := hne.card_pos; omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    apply hnt
    simp only [Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨x, hsub (Finset.mem_singleton_self x), rfl⟩

-- On `n ≥ 3` taxa, an unrooted binary tree has `n - 3` internal splits.
theorem card_internalClusters_clusterSet_add_three (T : UnrootedBinaryTree X) (a : X)
    (h : 3 ≤ Fintype.card X) :
    (internalClusters (univ.erase a) (clusterSet T a)).card + 3 = Fintype.card X := by
  rw [internalClusters_clusterSet]
  exact card_clusterSet_sdiff_add_three a h T

/-- **Tree profiles: the support of a split.** Let `T` be a profile of unrooted binary phylogenetic
trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a reference
taxon `a`. The support of a split in a sub-profile, a finite set of indices, is the number of its
trees having that split.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Background, where it is the number of trees of the profile containing
the bipartition. -/
noncomputable def splitSupport (T : ι → UnrootedBinaryTree X) (a : X) (s : Finset ι)
    (A : Finset X) : ℕ :=
  (s.filter fun i => A ∈ clusterSet (T i) a).card

/-- **Tree profiles: the majority splits of a sub-profile.** Let `T` be a profile of unrooted binary
phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a
reference taxon `a`. The majority splits of a sub-profile are the splits of its trees with at least
two taxa on the side away from `a`, other than the split that separates `a` alone, and with support
more than half the number of its trees.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Background, where a bipartition is a majority bipartition when its
support exceeds half the size of the profile, and the majority-rule consensus tree consists of the
majority bipartitions. -/
noncomputable def majorityInternalSplits (T : ι → UnrootedBinaryTree X) (a : X) (s : Finset ι) :
    Finset (Finset X) :=
  (s.biUnion fun i => internalClusters (univ.erase a) (clusterSet (T i) a)).filter
    fun A => s.card < 2 * splitSupport T a s A

/-- **Tree profiles: the weight of the majority consensus tree of a sub-profile.** Let `T` be a
profile of unrooted binary phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its
set of splits seen from a reference taxon `a`. The weight of the majority-rule consensus tree of a
sub-profile is the sum of the supports of its majority splits.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Background, the weight $W_\pi(C)$ of the consensus tree. -/
noncomputable def consensusWeight (T : ι → UnrootedBinaryTree X) (a : X) (s : Finset ι) : ℕ :=
  ∑ A ∈ majorityInternalSplits T a s, splitSupport T a s A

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
theorem mem_majorityInternalSplits_iff {T : ι → UnrootedBinaryTree X} {a : X} {s : Finset ι}
    {A : Finset X} :
    A ∈ majorityInternalSplits T a s ↔
      (∃ i ∈ s, A ∈ internalClusters (univ.erase a) (clusterSet (T i) a)) ∧
        s.card < 2 * splitSupport T a s A := by
  simp [majorityInternalSplits, Finset.mem_filter, Finset.mem_biUnion]

omit [DecidableEq ι] in
theorem splitSupport_le_card {T : ι → UnrootedBinaryTree X} {a : X} {s : Finset ι}
    {A : Finset X} : splitSupport T a s A ≤ s.card :=
  Finset.card_filter_le _ _

-- On a nonempty profile, the majority splits of `Cslib.Bioinformatics.Phylogenetics.Splits` are
-- the majority internal splits of the whole profile together with the trivial clusters.
theorem majoritySplits_eq_union {κ : Type} [Fintype κ] [Nonempty κ]
    (T : κ → UnrootedBinaryTree X) (a : X) :
    majoritySplits T a =
      majorityInternalSplits T a univ ∪ insert (univ.erase a) ((univ.erase a).image ({·})) := by
  have htriv : ∀ i, insert (univ.erase a) ((univ.erase a).image ({·})) ⊆ clusterSet (T i) a :=
    fun i => insert_image_singleton_subset_clusterSet (T i) a
  ext A
  simp only [majoritySplits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    mem_majorityInternalSplits_iff, splitSupport, Finset.card_univ]
  constructor
  · intro h
    by_cases hA : A ∈ insert (univ.erase a) ((univ.erase a).image ({·}))
    · exact Or.inr hA
    · left
      obtain ⟨i, hi⟩ : (Finset.univ.filter fun i => A ∈ clusterSet (T i) a).Nonempty := by
        rw [← Finset.card_pos]
        omega
      refine ⟨⟨i, ?_⟩, h⟩
      rw [internalClusters_clusterSet]
      exact Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hi).2, hA⟩
  · rintro (⟨-, h⟩ | hA)
    · exact h
    · have : (Finset.univ.filter fun i => A ∈ clusterSet (T i) a) = univ := by
        ext i
        simp [htriv i hA]
      rw [this, Finset.card_univ]
      have := Fintype.card_pos (α := κ)
      omega

/-! ### The single-class and atomic scores -/

-- In a one-tree profile every internal split is a majority split, with support `1`.
omit [DecidableEq ι] in
theorem majorityInternalSplits_singleton (T : ι → UnrootedBinaryTree X) (a : X) (i : ι) :
    majorityInternalSplits T a {i} = internalClusters (univ.erase a) (clusterSet (T i) a) := by
  classical
  ext A
  rw [mem_majorityInternalSplits_iff]
  constructor
  · rintro ⟨⟨j, hj, hA⟩, -⟩
    rwa [Finset.mem_singleton.1 hj] at hA
  · intro hA
    have hmem : A ∈ clusterSet (T i) a := (mem_internalClusters_iff.1 hA).1
    refine ⟨⟨i, Finset.mem_singleton_self i, hA⟩, ?_⟩
    have : splitSupport T a {i} A = 1 := by
      rw [splitSupport, Finset.filter_singleton, ite_eq_left hmem, Finset.card_singleton]
    rw [this, Finset.card_singleton]
    omega

omit [DecidableEq ι] in
theorem splitSupport_singleton_of_mem {T : ι → UnrootedBinaryTree X} {a : X} {i : ι}
    {A : Finset X} (hA : A ∈ internalClusters (univ.erase a) (clusterSet (T i) a)) :
    splitSupport T a {i} A = 1 := by
  classical
  rw [splitSupport, Finset.filter_singleton, ite_eq_left (mem_internalClusters_iff.1 hA).1,
    Finset.card_singleton]

omit [DecidableEq ι] in
theorem consensusWeight_singleton (T : ι → UnrootedBinaryTree X) (a : X) (i : ι) :
    consensusWeight T a {i} = (internalClusters (univ.erase a) (clusterSet (T i) a)).card := by
  rw [consensusWeight, majorityInternalSplits_singleton]
  rw [Finset.sum_congr rfl fun A hA => splitSupport_singleton_of_mem hA]
  simp

theorem generalizedScore_top [Fintype ι] (T : ι → UnrootedBinaryTree X) (a : X)
    (h : (univ : Finset ι).Nonempty) :
    generalizedScore T a (Finpartition.indiscrete h.ne_empty) =
      Fintype.card ι * consensusWeight T a univ := by
  rw [generalizedScore, Finpartition.indiscrete_parts, Finset.sum_singleton, Finset.card_univ]

theorem generalizedScore_bot [Fintype ι] (T : ι → UnrootedBinaryTree X) (a : X) :
    generalizedScore T a ⊥ = ∑ i, (internalClusters (univ.erase a) (clusterSet (T i) a)).card := by
  rw [generalizedScore, Finpartition.parts_bot]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, Finset.card_singleton, one_mul]
  exact consensusWeight_singleton T a i

/-! ### Two trees -/

-- In a two-tree profile the majority splits are the internal splits shared by both trees.
theorem majorityInternalSplits_pair (T : Fin 2 → UnrootedBinaryTree X) (a : X) :
    majorityInternalSplits T a univ =
      internalClusters (univ.erase a) (clusterSet (T 0) a) ∩
        internalClusters (univ.erase a) (clusterSet (T 1) a) := by
  classical
  have hcard : (univ : Finset (Fin 2)).card = 2 := by simp
  ext A
  rw [mem_majorityInternalSplits_iff, Finset.mem_inter, hcard]
  constructor
  · rintro ⟨⟨i, -, hA⟩, hs⟩
    have hA' := (mem_internalClusters_iff.1 hA).2
    have h2 : 2 ≤ splitSupport T a univ A := by omega
    have hall : ∀ j : Fin 2, A ∈ clusterSet (T j) a := by
      intro j
      by_contra hj
      have hsub : (univ.filter fun i => A ∈ clusterSet (T i) a) ⊆ univ.erase j := by
        intro i hi
        rw [Finset.mem_erase]
        exact ⟨fun h => hj (h ▸ (Finset.mem_filter.1 hi).2), Finset.mem_univ i⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), hcard] at this
      rw [splitSupport] at h2
      omega
    exact ⟨mem_internalClusters_iff.2 ⟨hall 0, hA'⟩, mem_internalClusters_iff.2 ⟨hall 1, hA'⟩⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨0, Finset.mem_univ 0, h0⟩, ?_⟩
    have hfilter : (univ.filter fun i : Fin 2 => A ∈ clusterSet (T i) a) = univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i
      · exact (mem_internalClusters_iff.1 h0).1
      · exact (mem_internalClusters_iff.1 h1).1
    rw [splitSupport, hfilter, hcard]
    omega

theorem splitSupport_pair_of_mem {T : Fin 2 → UnrootedBinaryTree X} {a : X} {A : Finset X}
    (hA : A ∈ majorityInternalSplits T a univ) : splitSupport T a univ A = 2 := by
  classical
  rw [majorityInternalSplits_pair, Finset.mem_inter] at hA
  have hfilter : (univ.filter fun i : Fin 2 => A ∈ clusterSet (T i) a) = univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases i
    · exact (mem_internalClusters_iff.1 hA.1).1
    · exact (mem_internalClusters_iff.1 hA.2).1
  rw [splitSupport, hfilter]
  simp

theorem consensusWeight_pair (T : Fin 2 → UnrootedBinaryTree X) (a : X) :
    consensusWeight T a univ =
      2 * (internalClusters (univ.erase a) (clusterSet (T 0) a) ∩
        internalClusters (univ.erase a) (clusterSet (T 1) a)).card := by
  rw [consensusWeight, Finset.sum_congr rfl fun A hA => splitSupport_pair_of_mem hA,
    majorityInternalSplits_pair]
  simp [Finset.sum_const, mul_comm]

/-- **Tree profiles: the single-class and atomic scores.** Let `T` be a profile of unrooted binary
phylogenetic trees on the taxa `X`, indexed by `ι`, each tree read as its set of splits seen from a
reference taxon `a`. The generalized score of the partition into one class is the number of trees
times the weight of the majority consensus tree of the whole profile. The generalized score of the
partition into singletons is the sum over the trees of their numbers of internal splits, which for
$n \ge 3$ taxa is the number of trees times $n - 3$.

Source's version: the source's trees need not be resolved, so it states the atomic value as
$W^m = \sum_i n_i \le m(n - 3)$; here the trees are binary, and the bound holds with equality.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Definition 1 and the text after it. -/
theorem generalizedScore_values [Fintype ι] (T : ι → UnrootedBinaryTree X) (a : X) :
    (∀ h : (univ : Finset ι).Nonempty,
        generalizedScore T a (Finpartition.indiscrete h.ne_empty) =
          Fintype.card ι * consensusWeight T a univ) ∧
      generalizedScore T a ⊥ =
        ∑ i, (internalClusters (univ.erase a) (clusterSet (T i) a)).card ∧
      (3 ≤ Fintype.card X →
        generalizedScore T a ⊥ = Fintype.card ι * (Fintype.card X - 3)) := by
  refine ⟨fun h => generalizedScore_top T a h, generalizedScore_bot T a, fun hX => ?_⟩
  rw [generalizedScore_bot]
  have : ∀ i : ι, (internalClusters (univ.erase a) (clusterSet (T i) a)).card =
      Fintype.card X - 3 := by
    intro i
    have := card_internalClusters_clusterSet_add_three (T i) a hX
    omega
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp [Finset.card_univ]

/-- **Tree profiles: a single consensus of two trees.** For a profile of two unrooted binary
phylogenetic trees on the taxa `X`, seen from a reference taxon `a`, with $n_1$ and $n_2$ internal
splits of which they share $k$, the generalized score of the partition into one class is $4k$, that
of the partition into singletons is $n_1 + n_2$, and the single class scores higher exactly when
$4k > n_1 + n_2$. For $n \ge 3$ taxa both trees have $n - 3$ internal splits, so the single class
scores higher exactly when they share more than half of them, that is when $2k > n - 3$.

Source's version: Proposition 1 there takes two trees with any numbers $n_1$ and $n_2$ of internal
edges, not necessarily resolved, where here both trees are binary. Its proof writes
$W^1 = 2 \times k$ and concludes $k > (n_1 + n_2)/2$; $W^1 = 4k$ and the criterion
$4k > n_1 + n_2$ are derived here from its Definition 1.

Source: A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC
Bioinformatics 14 (2013), 46, Proposition 1. -/
theorem generalizedScore_pair (T : Fin 2 → UnrootedBinaryTree X) (a : X) :
    generalizedScore T a (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) =
        4 * (internalClusters (univ.erase a) (clusterSet (T 0) a) ∩
          internalClusters (univ.erase a) (clusterSet (T 1) a)).card ∧
      generalizedScore T a ⊥ =
        (internalClusters (univ.erase a) (clusterSet (T 0) a)).card +
          (internalClusters (univ.erase a) (clusterSet (T 1) a)).card ∧
      (generalizedScore T a ⊥ <
          generalizedScore T a (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) ↔
        (internalClusters (univ.erase a) (clusterSet (T 0) a)).card +
            (internalClusters (univ.erase a) (clusterSet (T 1) a)).card <
          4 * (internalClusters (univ.erase a) (clusterSet (T 0) a) ∩
            internalClusters (univ.erase a) (clusterSet (T 1) a)).card) ∧
      (3 ≤ Fintype.card X →
        (internalClusters (univ.erase a) (clusterSet (T 0) a)).card = Fintype.card X - 3 ∧
          (internalClusters (univ.erase a) (clusterSet (T 1) a)).card = Fintype.card X - 3 ∧
          (generalizedScore T a ⊥ <
              generalizedScore T a (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) ↔
            Fintype.card X - 3 <
              2 * (internalClusters (univ.erase a) (clusterSet (T 0) a) ∩
                internalClusters (univ.erase a) (clusterSet (T 1) a)).card)) := by
  have hcard : Fintype.card (Fin 2) = 2 := by simp
  have htop : generalizedScore T a (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) =
      4 * (internalClusters (univ.erase a) (clusterSet (T 0) a) ∩
        internalClusters (univ.erase a) (clusterSet (T 1) a)).card := by
    rw [generalizedScore_top T a Finset.univ_nonempty, hcard, consensusWeight_pair]
    omega
  have hbot : generalizedScore T a ⊥ =
      (internalClusters (univ.erase a) (clusterSet (T 0) a)).card +
        (internalClusters (univ.erase a) (clusterSet (T 1) a)).card := by
    rw [generalizedScore_bot, Fin.sum_univ_two]
  refine ⟨htop, hbot, by rw [htop, hbot], fun hX => ?_⟩
  have h0 := card_internalClusters_clusterSet_add_three (T 0) a hX
  have h1 := card_internalClusters_clusterSet_add_three (T 1) a hX
  refine ⟨by omega, by omega, ?_⟩
  rw [htop, hbot]
  omega

end Domains.Biology.Phylogenetics.MultipleConsensusTrees
