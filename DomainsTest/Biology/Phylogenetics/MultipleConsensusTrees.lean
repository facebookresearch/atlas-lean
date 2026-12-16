/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MultipleConsensusTrees
import Mathlib.Tactic.NormNum

/-!
# Tests for the generalized score of a tree profile

The support of a split in a sub-profile, the weight of a one-tree profile, and the single-class and
singleton scores on abstract profiles; then concrete trees, given by their clusters seen from the
taxon `0`: two trees on four taxa, two pairs of trees on five taxa that satisfy the hypotheses of
the two-tree comparison, one with a single consensus and one with an atomic one, and the profile of
five trees on seven taxa of Guénoche's Example 2.
-/

open Finset
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters)
open Domains.Biology.Phylogenetics.MultipleConsensusTrees

namespace DomainsTest.Biology.Phylogenetics.MultipleConsensusTrees

/-! ### Abstract profiles -/

section Abstract

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The support of a split is at most the size of the sub-profile. -/
example {ι : Type} [DecidableEq ι] (T : ι → UnrootedBinaryTree X) (a : X) (s : Finset ι)
    (A : Finset X) : splitSupport T a s A ≤ s.card :=
  Finset.card_filter_le _ _

/-- The support in the empty sub-profile is zero. -/
example {ι : Type} (T : ι → UnrootedBinaryTree X) (a : X) (A : Finset X) :
    splitSupport T a ∅ A = 0 := by
  simp [splitSupport]

/-- A one-tree profile: every internal split is a majority split. -/
example {ι : Type} (T : ι → UnrootedBinaryTree X) (a : X) (i : ι) :
    majorityInternalSplits T a {i} = internalClusters (univ.erase a) (clusterSet (T i) a) :=
  majorityInternalSplits_singleton T a i

/-- A one-tree profile: each majority split has support one, so the weight counts the splits. -/
example {ι : Type} (T : ι → UnrootedBinaryTree X) (a : X) (i : ι) :
    consensusWeight T a {i} = (internalClusters (univ.erase a) (clusterSet (T i) a)).card :=
  consensusWeight_singleton T a i

/-- A binary tree on `n ≥ 3` taxa has `n - 3` internal splits: on five taxa, two. -/
example (T : UnrootedBinaryTree (Fin 5)) (a : Fin 5) :
    (internalClusters (univ.erase a) (clusterSet T a)).card = 2 := by
  have h := card_internalClusters_clusterSet_add_three T a (by simp)
  simp only [Fintype.card_fin] at h
  omega

/-- The score of the partition into singletons, on a profile of `m` trees on five taxa, is
`2 m`: each tree contributes its two internal splits. -/
example {ι : Type} [DecidableEq ι] [Fintype ι] (T : ι → UnrootedBinaryTree (Fin 5)) (a : Fin 5) :
    generalizedScore T a ⊥ = Fintype.card ι * 2 := by
  have h := (generalizedScore_values T a).2.2 (by simp)
  simpa using h

/-- On a nonempty profile, the majority splits of `Splits` add the trivial clusters to the majority
internal splits. -/
example {κ : Type} [Fintype κ] [Nonempty κ] (T : κ → UnrootedBinaryTree X) (a : X) :
    majorityInternalSplits T a univ ⊆ majoritySplits T a := by
  rw [majoritySplits_eq_union]
  exact Finset.subset_union_left

end Abstract

/-! ### Two trees on four taxa -/

/-- The clusters of `((1,2),3)` seen from taxon `0`. -/
def H₁ : Finset (Finset (Fin 4)) := {{1, 2, 3}, {1, 2}, {1}, {2}, {3}}

/-- The clusters of `((1,3),2)` seen from taxon `0`. -/
def H₂ : Finset (Finset (Fin 4)) := {{1, 2, 3}, {1, 3}, {1}, {2}, {3}}

theorem isBinaryHierarchy_H₁ : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 4)) H₁ := by
  unfold IsBinaryHierarchy H₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem isBinaryHierarchy_H₂ : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 4)) H₂ := by
  unfold IsBinaryHierarchy H₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The tree with the internal split `{1, 2} | {0, 3}`. -/
noncomputable def T₁ : UnrootedBinaryTree (Fin 4) :=
  (exists_clusterSet_eq 0 H₁ isBinaryHierarchy_H₁).choose

/-- The tree with the internal split `{1, 3} | {0, 2}`. -/
noncomputable def T₂ : UnrootedBinaryTree (Fin 4) :=
  (exists_clusterSet_eq 0 H₂ isBinaryHierarchy_H₂).choose

theorem clusterSet_T₁ : clusterSet T₁ 0 = H₁ :=
  (exists_clusterSet_eq 0 H₁ isBinaryHierarchy_H₁).choose_spec

theorem clusterSet_T₂ : clusterSet T₂ 0 = H₂ :=
  (exists_clusterSet_eq 0 H₂ isBinaryHierarchy_H₂).choose_spec

/-- Each tree has its one internal split. -/
example : internalClusters (univ.erase 0) (clusterSet T₁ 0) = {{1, 2}} ∧
    internalClusters (univ.erase 0) (clusterSet T₂ 0) = {{1, 3}} := by
  rw [clusterSet_T₁, clusterSet_T₂]
  decide

/-- In the profile of `T₁` and `T₂` the split `{1, 2}` has support one and the split `{1, 2, 3}`
two. -/
example : splitSupport ![T₁, T₂] 0 univ {1, 2} = 1 ∧
    splitSupport ![T₁, T₂] 0 univ {1, 2, 3} = 2 := by
  have h : ∀ i, clusterSet (![T₁, T₂] i) 0 = ![H₁, H₂] i := by
    intro i
    fin_cases i
    · exact clusterSet_T₁
    · exact clusterSet_T₂
  simp only [splitSupport, h]
  decide

/-- The profile of `T₁` and `T₂` has no majority internal split. -/
example : majorityInternalSplits ![T₁, T₂] 0 univ = ∅ := by
  rw [majorityInternalSplits_pair]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [clusterSet_T₁, clusterSet_T₂]
  decide

/-- The trees `T₁` and `T₂` share no internal split: the single class scores `0` and the singletons
`2`, so the profile has an atomic consensus. -/
example : generalizedScore ![T₁, T₂] 0 (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) = 0 ∧
    generalizedScore ![T₁, T₂] 0 ⊥ = 2 := by
  obtain ⟨htop, hbot, -, -⟩ := generalizedScore_pair ![T₁, T₂] 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htop hbot
  rw [htop, hbot, clusterSet_T₁, clusterSet_T₂]
  decide

/-- The profile of `T₁` twice: the single class scores `4` and the singletons `2`, so the profile
has a single consensus. -/
example : generalizedScore ![T₁, T₁] 0 ⊥ <
    generalizedScore ![T₁, T₁] 0 (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) := by
  obtain ⟨-, -, hiff, -⟩ := generalizedScore_pair ![T₁, T₁] 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hiff
  rw [hiff, clusterSet_T₁]
  decide

/-! ### Two pairs of trees on five taxa

With the taxa `1, …, 5` written `0, …, 4`, the tree `A` has the internal splits `12|345` and
`45|123`, and the tree `B` the internal splits `13|245` and `24|135`. -/

/-- The clusters of `A` seen from taxon `0`. -/
def HA : Finset (Finset (Fin 5)) := {{1, 2, 3, 4}, {2, 3, 4}, {3, 4}, {1}, {2}, {3}, {4}}

/-- The clusters of `B` seen from taxon `0`. -/
def HB : Finset (Finset (Fin 5)) := {{1, 2, 3, 4}, {1, 3, 4}, {1, 3}, {1}, {2}, {3}, {4}}

theorem isBinaryHierarchy_HA : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 5)) HA := by
  unfold IsBinaryHierarchy HA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem isBinaryHierarchy_HB : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 5)) HB := by
  unfold IsBinaryHierarchy HB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The tree `A`. -/
noncomputable def TA : UnrootedBinaryTree (Fin 5) :=
  (exists_clusterSet_eq 0 HA isBinaryHierarchy_HA).choose

/-- The tree `B`. -/
noncomputable def TB : UnrootedBinaryTree (Fin 5) :=
  (exists_clusterSet_eq 0 HB isBinaryHierarchy_HB).choose

theorem clusterSet_TA : clusterSet TA 0 = HA :=
  (exists_clusterSet_eq 0 HA isBinaryHierarchy_HA).choose_spec

theorem clusterSet_TB : clusterSet TB 0 = HB :=
  (exists_clusterSet_eq 0 HB isBinaryHierarchy_HB).choose_spec

/-- The tree `A` twice: the two trees share both internal splits, `2 = k > (n - 3) / 2 = 1`, so the
single class wins, with the scores `8` and `4`. -/
example : generalizedScore ![TA, TA] 0 (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) = 8 ∧
    generalizedScore ![TA, TA] 0 ⊥ = 4 ∧
    generalizedScore ![TA, TA] 0 ⊥ <
      generalizedScore ![TA, TA] 0 (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) := by
  obtain ⟨htop, hbot, -, h5⟩ := generalizedScore_pair ![TA, TA] 0
  obtain ⟨-, -, hiff⟩ := h5 (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htop hbot hiff
  rw [hiff, htop, hbot, clusterSet_TA]
  decide

/-- The trees `A` and `B` share no internal split: the single class scores `0` and the singletons
`4`, so the profile has an atomic consensus. -/
example : generalizedScore ![TA, TB] 0 (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) = 0 ∧
    generalizedScore ![TA, TB] 0 ⊥ = 4 ∧
    ¬ generalizedScore ![TA, TB] 0 ⊥ <
      generalizedScore ![TA, TB] 0 (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) := by
  obtain ⟨htop, hbot, -, h5⟩ := generalizedScore_pair ![TA, TB] 0
  obtain ⟨-, -, hiff⟩ := h5 (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htop hbot hiff
  rw [hiff, htop, hbot, clusterSet_TA, clusterSet_TB]
  decide

/-! ### The profile of five trees on seven taxa of Guénoche's Example 2

The five trees of Figure 1 and Table 1 of A. Guénoche, BMC Bioinformatics 14 (2013), 46, with the
taxa `1, …, 7` written `0, …, 6`, by their clusters seen from taxon `0`. The single class scores
`W¹ = 5 · 7 = 35`, the partition into `{T₁, T₂, T₅}` and `{T₃, T₄}` scores
`W² = 3 · 9 + 2 · 6 = 39`, and the partition into singletons `W⁵ = 5 · 4 = 20`, as in Example 2
there. -/

/-- The clusters of the tree `T₁` of Table 1, with the internal splits
`12|34567`, `123|4567`, `12345|67` and `12367|45`. -/
def E1H : Finset (Finset (Fin 7)) :=
  {{1, 2, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {3, 4, 5, 6}, {5, 6}, {3, 4}, {1}, {2}, {3}, {4}, {5},
    {6}}

set_option maxRecDepth 4000 in
theorem isBinaryHierarchy_E1H : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 7)) E1H := by
  unfold IsBinaryHierarchy E1H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The tree `T₁` of Table 1. -/
noncomputable def E1 : UnrootedBinaryTree (Fin 7) :=
  (exists_clusterSet_eq 0 E1H isBinaryHierarchy_E1H).choose

theorem clusterSet_E1 : clusterSet E1 0 = E1H :=
  (exists_clusterSet_eq 0 E1H isBinaryHierarchy_E1H).choose_spec

/-- The clusters of the tree `T₂` of Table 1, with the internal splits
`12|34567`, `123|4567`, `12346|57` and `12357|46`. -/
def E2H : Finset (Finset (Fin 7)) :=
  {{1, 2, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {3, 4, 5, 6}, {4, 6}, {3, 5}, {1}, {2}, {3}, {4}, {5},
    {6}}

set_option maxRecDepth 4000 in
theorem isBinaryHierarchy_E2H : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 7)) E2H := by
  unfold IsBinaryHierarchy E2H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The tree `T₂` of Table 1. -/
noncomputable def E2 : UnrootedBinaryTree (Fin 7) :=
  (exists_clusterSet_eq 0 E2H isBinaryHierarchy_E2H).choose

theorem clusterSet_E2 : clusterSet E2 0 = E2H :=
  (exists_clusterSet_eq 0 E2H isBinaryHierarchy_E2H).choose_spec

/-- The clusters of the tree `T₃` of Table 1, with the internal splits
`12345|67`, `13|24567`, `135|2467` and `1235|467`. -/
def E3H : Finset (Finset (Fin 7)) :=
  {{1, 2, 3, 4, 5, 6}, {1, 3, 4, 5, 6}, {1, 3, 5, 6}, {3, 5, 6}, {5, 6}, {1}, {2}, {3}, {4}, {5},
    {6}}

set_option maxRecDepth 4000 in
theorem isBinaryHierarchy_E3H : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 7)) E3H := by
  unfold IsBinaryHierarchy E3H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The tree `T₃` of Table 1. -/
noncomputable def E3 : UnrootedBinaryTree (Fin 7) :=
  (exists_clusterSet_eq 0 E3H isBinaryHierarchy_E3H).choose

theorem clusterSet_E3 : clusterSet E3 0 = E3H :=
  (exists_clusterSet_eq 0 E3H isBinaryHierarchy_E3H).choose_spec

/-- The clusters of the tree `T₄` of Table 1, with the internal splits
`12345|67`, `135|2467`, `1235|467` and `15|23467`. -/
def E4H : Finset (Finset (Fin 7)) :=
  {{1, 2, 3, 4, 5, 6}, {1, 2, 3, 5, 6}, {1, 3, 5, 6}, {3, 5, 6}, {5, 6}, {1}, {2}, {3}, {4}, {5},
    {6}}

set_option maxRecDepth 4000 in
theorem isBinaryHierarchy_E4H : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 7)) E4H := by
  unfold IsBinaryHierarchy E4H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The tree `T₄` of Table 1. -/
noncomputable def E4 : UnrootedBinaryTree (Fin 7) :=
  (exists_clusterSet_eq 0 E4H isBinaryHierarchy_E4H).choose

theorem clusterSet_E4 : clusterSet E4 0 = E4H :=
  (exists_clusterSet_eq 0 E4H isBinaryHierarchy_E4H).choose_spec

/-- The clusters of the tree `T₅` of Table 1, with the internal splits
`123|4567`, `12345|67`, `12367|45` and `13|24567`. -/
def E5H : Finset (Finset (Fin 7)) :=
  {{1, 2, 3, 4, 5, 6}, {1, 3, 4, 5, 6}, {3, 4, 5, 6}, {5, 6}, {3, 4}, {1}, {2}, {3}, {4}, {5},
    {6}}

set_option maxRecDepth 4000 in
theorem isBinaryHierarchy_E5H : IsBinaryHierarchy (Finset.univ.erase (0 : Fin 7)) E5H := by
  unfold IsBinaryHierarchy E5H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The tree `T₅` of Table 1. -/
noncomputable def E5 : UnrootedBinaryTree (Fin 7) :=
  (exists_clusterSet_eq 0 E5H isBinaryHierarchy_E5H).choose

theorem clusterSet_E5 : clusterSet E5 0 = E5H :=
  (exists_clusterSet_eq 0 E5H isBinaryHierarchy_E5H).choose_spec

/-- The profile of the five trees. -/
noncomputable def E : Fin 5 → UnrootedBinaryTree (Fin 7) := ![E1, E2, E3, E4, E5]

theorem clusterSet_E (i : Fin 5) : clusterSet (E i) 0 = ![E1H, E2H, E3H, E4H, E5H] i := by
  fin_cases i
  · exact clusterSet_E1
  · exact clusterSet_E2
  · exact clusterSet_E3
  · exact clusterSet_E4
  · exact clusterSet_E5

/-- The majority consensus tree of the whole profile has the splits `123|4567` and `12345|67`, of
supports `3` and `4`: its weight is `7`. -/
theorem consensusWeight_E : consensusWeight E 0 univ = 7 := by
  simp only [consensusWeight, majorityInternalSplits, splitSupport, clusterSet_E]
  decide

/-- The class `{T₁, T₂, T₅}`: the split `123|4567` has support `3`, and `12|34567`, `12345|67` and
`12367|45` support `2`, so the weight is `9`. -/
theorem consensusWeight_E_class₁ : consensusWeight E 0 {0, 1, 4} = 9 := by
  simp only [consensusWeight, majorityInternalSplits, splitSupport, clusterSet_E]
  decide

/-- The class `{T₃, T₄}`: its three shared splits `12345|67`, `135|2467` and `1235|467` have support
`2`, so the weight is `6`. -/
theorem consensusWeight_E_class₂ : consensusWeight E 0 {2, 3} = 6 := by
  simp only [consensusWeight, majorityInternalSplits, splitSupport, clusterSet_E]
  decide

/-- The partition of the profile into the classes `{T₁, T₂, T₅}` and `{T₃, T₄}`. -/
def partitionE : Finpartition (univ : Finset (Fin 5)) where
  parts := {{0, 1, 4}, {2, 3}}
  supIndep := by
    rw [Finset.supIndep_pair (by decide)]
    decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The single class scores `35`. -/
example : generalizedScore E 0 (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) = 35 := by
  rw [(generalizedScore_values E 0).1 Finset.univ_nonempty, consensusWeight_E]
  rfl

/-- The partition into `{T₁, T₂, T₅}` and `{T₃, T₄}` scores `39`, more than the single class. -/
example : generalizedScore E 0 partitionE = 39 := by
  rw [generalizedScore]
  change ∑ s ∈ ({{0, 1, 4}, {2, 3}} : Finset (Finset (Fin 5))),
    s.card * consensusWeight E 0 s = 39
  rw [Finset.sum_pair (by decide), consensusWeight_E_class₁, consensusWeight_E_class₂]
  rfl

/-- The partition into singletons scores `20 = 5 (7 - 3)`. -/
example : generalizedScore E 0 ⊥ = 20 := by
  rw [(generalizedScore_values E 0).2.2 (by simp)]
  rfl

end DomainsTest.Biology.Phylogenetics.MultipleConsensusTrees
