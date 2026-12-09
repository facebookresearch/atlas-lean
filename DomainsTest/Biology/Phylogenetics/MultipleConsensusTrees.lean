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

The support of a split in a sub-profile, the weight of a one-tree profile, the single-class and
singleton scores, and the two-tree comparison, on abstract profiles whose trees are given by
their split sets.
-/

open Finset
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.MultipleConsensusTrees

namespace DomainsTest.Biology.Phylogenetics.MultipleConsensusTrees

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The support of a split is at most the size of the sub-profile. -/
example {ι : Type} [DecidableEq ι] (T : ι → UnrootedBinaryTree X) (a : X) (s : Finset ι)
    (A : Finset X) : support T a s A ≤ s.card :=
  support_le_card

/-- The support in the empty sub-profile is zero. -/
example {ι : Type} [DecidableEq ι] (T : ι → UnrootedBinaryTree X) (a : X) (A : Finset X) :
    support T a ∅ A = 0 := by
  simp [support]

/-- A one-tree profile: every internal split is a majority split. -/
example {ι : Type} [DecidableEq ι] (T : ι → UnrootedBinaryTree X) (a : X) (i : ι) :
    majoritySplits T a {i} = internalSplits (T i) a :=
  majoritySplits_singleton T a i

/-- A one-tree profile: each majority split has support one, so the weight counts the splits. -/
example {ι : Type} [DecidableEq ι] (T : ι → UnrootedBinaryTree X) (a : X) (i : ι) :
    consensusWeight T a {i} = (internalSplits (T i) a).card :=
  consensusWeight_singleton T a i

/-- A binary tree on `n ≥ 3` taxa has `n - 3` internal splits: on five taxa, two. -/
example (T : UnrootedBinaryTree (Fin 5)) (a : Fin 5) : (internalSplits T a).card = 2 := by
  have h := card_internalSplits_add_three T a (by simp)
  simp only [Fintype.card_fin] at h
  omega

/-- A binary tree on four taxa has exactly one internal split. -/
example (T : UnrootedBinaryTree (Fin 4)) (a : Fin 4) : (internalSplits T a).card = 1 := by
  have h := card_internalSplits_add_three T a (by simp)
  simp only [Fintype.card_fin] at h
  omega

/-- The score of the partition into singletons, on a profile of `m` trees on five taxa, is
`2 m`: each tree contributes its two internal splits. -/
example {ι : Type} [DecidableEq ι] [Fintype ι] (T : ι → UnrootedBinaryTree (Fin 5)) (a : Fin 5) :
    generalizedScore T a ⊥ = Fintype.card ι * 2 := by
  have h := (generalizedScore_values T a).2.2 (by simp)
  simpa using h

/-- Two trees on five taxa sharing both internal splits: the single class scores `8`, the
singletons `4`, so the profile has a single consensus. -/
example (T : Fin 2 → UnrootedBinaryTree (Fin 5)) (a : Fin 5)
    (hshare : internalSplits (T 0) a = internalSplits (T 1) a) :
    generalizedScore T a ⊥ < generalizedScore T a
      (Finpartition.indiscrete (Finset.nonempty_iff_ne_empty.1 Finset.univ_nonempty)) := by
  obtain ⟨htop, hbot, hiff⟩ := generalizedScore_pair T a
  have h0 : (internalSplits (T 0) a).card = 2 := by
    have h := card_internalSplits_add_three (T 0) a (by simp)
    simp only [Fintype.card_fin] at h
    omega
  have h1 : (internalSplits (T 1) a).card = 2 := by
    have h := card_internalSplits_add_three (T 1) a (by simp)
    simp only [Fintype.card_fin] at h
    omega
  have hk : (internalSplits (T 0) a ∩ internalSplits (T 1) a).card = 2 := by
    rw [← hshare, Finset.inter_self, h0]
  rw [hiff, h0, h1, hk]
  norm_num

/-- Two trees on five taxa sharing no internal split: the single class scores `0` and the
singletons `4`, so the profile has an atomic consensus. -/
example (T : Fin 2 → UnrootedBinaryTree (Fin 5)) (a : Fin 5)
    (hdisj : Disjoint (internalSplits (T 0) a) (internalSplits (T 1) a)) :
    ¬ generalizedScore T a ⊥ < generalizedScore T a
      (Finpartition.indiscrete (Finset.nonempty_iff_ne_empty.1 Finset.univ_nonempty)) := by
  obtain ⟨htop, hbot, hiff⟩ := generalizedScore_pair T a
  have h0 : (internalSplits (T 0) a).card = 2 := by
    have h := card_internalSplits_add_three (T 0) a (by simp)
    simp only [Fintype.card_fin] at h
    omega
  have h1 : (internalSplits (T 1) a).card = 2 := by
    have h := card_internalSplits_add_three (T 1) a (by simp)
    simp only [Fintype.card_fin] at h
    omega
  have hk : (internalSplits (T 0) a ∩ internalSplits (T 1) a).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty]
  rw [hiff, h0, h1, hk]
  norm_num

end DomainsTest.Biology.Phylogenetics.MultipleConsensusTrees
