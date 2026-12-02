/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Tests for subtree Helly

The three subtrees of a four-vertex star share its center. Each pair has a leaf as
an intersection witness. Two consecutive edges of the infinite path on `ℕ` give an
infinite-tree client, and the empty family has a witness on a singleton tree.
The three two-element subsets of `Fin 3` show the need for acyclicity on the triangle and
for induced connectivity on the three-vertex path. Two disjoint singleton subtrees of the
star show the need for pairwise intersection.
-/

open SimpleGraph

private theorem connected_induce_pair {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) : (G.induce ({a, b} : Set V)).Connected := by
  let left : ({a, b} : Set V) := ⟨a, by simp⟩
  let right : ({a, b} : Set V) := ⟨b, by simp⟩
  have cases_pair (u : ({a, b} : Set V)) : u = left ∨ u = right := by
    have hu : u.val = a ∨ u.val = b := u.property
    exact hu.imp Subtype.ext Subtype.ext
  have hEdge : (G.induce ({a, b} : Set V)).Adj left right := hab
  let : Nonempty ({a, b} : Set V) := ⟨left⟩
  constructor
  intro u v
  rcases cases_pair u with rfl | rfl <;> rcases cases_pair v with rfl | rfl
  · exact Reachable.rfl
  · exact hEdge.reachable
  · exact hEdge.symm.reachable
  · exact Reachable.rfl

private theorem star_subtrees :
    ∃ v : Fin 4, v = 0 ∧ v ∈ ({0, 1, 2} : Set (Fin 4)) ∧
      v ∈ ({0, 2, 3} : Set (Fin 4)) ∧ v ∈ ({0, 1, 3} : Set (Fin 4)) := by
  classical
  let T := starGraph (0 : Fin 4)
  let A : Set (Fin 4) := {0, 1, 2}
  let B : Set (Fin 4) := {0, 2, 3}
  let C : Set (Fin 4) := {0, 1, 3}
  let F : Finset (Set (Fin 4)) := {A, B, C}
  have hTree : T.IsTree := isTree_starGraph 0
  have hConnected (S : Set (Fin 4)) (h0 : 0 ∈ S) : (T.induce S).Connected := by
    apply Connected.of_isUniversal (v := ⟨0, h0⟩)
    intro w hw
    exact starGraph_center_adj (fun he ↦ hw (Subtype.ext he))
  have hConn : ∀ S ∈ F, (T.induce S).Connected := by
    intro S hS
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    all_goals exact hConnected _ (by simp [A, B, C])
  have hPair : ∀ S ∈ F, ∀ R ∈ F, (S ∩ R).Nonempty := by
    intro S hS R hR
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS hR
    rcases hS with rfl | rfl | rfl <;> rcases hR with rfl | rfl | rfl
    · exact ⟨1, by simp [A]⟩
    · exact ⟨2, by simp [A, B]⟩
    · exact ⟨1, by simp [A, C]⟩
    · exact ⟨2, by simp [A, B]⟩
    · exact ⟨2, by simp [B]⟩
    · exact ⟨3, by simp [B, C]⟩
    · exact ⟨1, by simp [A, C]⟩
    · exact ⟨3, by simp [B, C]⟩
    · exact ⟨1, by simp [C]⟩
  obtain ⟨v, hv⟩ := hTree.exists_forall_mem_of_pairwise_inter_nonempty F hConn hPair
  have hvA := hv A (by simp [F])
  have hvB := hv B (by simp [F])
  have hvC := hv C (by simp [F])
  refine ⟨v, ?_, hvA, hvB, hvC⟩
  change v = 0 ∨ v = 1 ∨ v = 2 at hvA
  rcases hvA with rfl | rfl | rfl
  · rfl
  · simp [B] at hvB
  · simp [C] at hvC

private theorem nat_path_subtrees :
    ∃ v : ℕ, v = 1 ∧ v ∈ ({0, 1} : Set ℕ) ∧ v ∈ ({1, 2} : Set ℕ) := by
  classical
  let A : Set ℕ := {0, 1}
  let B : Set ℕ := {1, 2}
  let F : Finset (Set ℕ) := {A, B}
  have hTree : (hasse ℕ).IsTree :=
    ⟨⟨preconnected_hasse_of_succOrder ℕ⟩, isAcyclic_hasse_of_linearOrder ℕ⟩
  have hEdge (n : ℕ) : (hasse ℕ).Adj n (n + 1) :=
    hasse_adj.mpr (Or.inl ⟨Nat.lt_succ_self n, fun _ h₁ h₂ ↦ by omega⟩)
  have hConn : ∀ S ∈ F, ((hasse ℕ).induce S).Connected := by
    intro S hS
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact connected_induce_pair (hEdge 0)
    · exact connected_induce_pair (hEdge 1)
  have hOne : ∀ S ∈ F, (1 : ℕ) ∈ S := by
    intro S hS
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> simp [A, B]
  obtain ⟨v, hv⟩ := hTree.exists_forall_mem_of_pairwise_inter_nonempty F hConn
    (fun S hS R hR ↦ ⟨1, hOne S hS, hOne R hR⟩)
  have hvA := hv A (by simp [F])
  have hvB := hv B (by simp [F])
  refine ⟨v, ?_, hvA, hvB⟩
  change v = 0 ∨ v = 1 at hvA
  rcases hvA with rfl | rfl
  · simp [B] at hvB
  · rfl

private theorem empty_family :
    ∃ v : Unit, ∀ S ∈ (∅ : Finset (Set Unit)), v ∈ S :=
  (isTree_starGraph ()).exists_forall_mem_of_pairwise_inter_nonempty ∅ (by simp) (by simp)

private theorem three_pairs_counterexamples :
    ∃ F : Finset (Set (Fin 3)),
      (∀ S ∈ F, ∀ R ∈ F, (S ∩ R).Nonempty) ∧
      (¬ ∃ v, ∀ S ∈ F, v ∈ S) ∧
      (⊤ : SimpleGraph (Fin 3)).Connected ∧ (¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic) ∧
      (∀ S ∈ F, ((⊤ : SimpleGraph (Fin 3)).induce S).Connected) ∧
      (pathGraph 3).IsTree ∧ (∃ S ∈ F, ¬ ((pathGraph 3).induce S).Connected) := by
  classical
  let A : Set (Fin 3) := {0, 1}
  let B : Set (Fin 3) := {1, 2}
  let C : Set (Fin 3) := {0, 2}
  let F : Finset (Set (Fin 3)) := {A, B, C}
  have hTop : (⊤ : SimpleGraph (Fin 3)).Connected :=
    Connected.of_isUniversal (v := 0) fun _ h ↦ (top_adj _ _).2 h
  refine ⟨F, ?_, ?_, hTop, ?_, ?_, isTree_pathGraph_add_one 2, C, by simp [F], ?_⟩
  · intro S hS R hR
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS hR
    rcases hS with rfl | rfl | rfl <;> rcases hR with rfl | rfl | rfl
    · exact ⟨0, by simp [A]⟩
    · exact ⟨1, by simp [A, B]⟩
    · exact ⟨0, by simp [A, C]⟩
    · exact ⟨1, by simp [A, B]⟩
    · exact ⟨1, by simp [B]⟩
    · exact ⟨2, by simp [B, C]⟩
    · exact ⟨0, by simp [A, C]⟩
    · exact ⟨2, by simp [B, C]⟩
    · exact ⟨0, by simp [C]⟩
  · rintro ⟨v, hv⟩
    have hvA := hv A (by simp [F])
    have hvB := hv B (by simp [F])
    have hvC := hv C (by simp [F])
    change v = 0 ∨ v = 1 at hvA
    rcases hvA with rfl | rfl
    · simp [B] at hvB
    · simp [C] at hvC
  · intro hAcyclic
    have hCard := (show (⊤ : SimpleGraph (Fin 3)).IsTree from ⟨hTop, hAcyclic⟩).card_edgeFinset
    rw [card_edgeFinset_top_eq_card_choose_two] at hCard
    simp at hCard
  · intro S hS
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact connected_induce_pair ((top_adj _ _).2 (by decide : (0 : Fin 3) ≠ 1))
    · exact connected_induce_pair ((top_adj _ _).2 (by decide : (1 : Fin 3) ≠ 2))
    · exact connected_induce_pair ((top_adj _ _).2 (by decide : (0 : Fin 3) ≠ 2))
  · intro hConnected
    let a : C := ⟨0, by simp [C]⟩
    let b : C := ⟨2, by simp [C]⟩
    have hBot : (pathGraph 3).induce C = ⊥ := by
      ext u v
      simp only [induce_adj, bot_adj, iff_false]
      have hu : u.val = 0 ∨ u.val = 2 := u.property
      have hv : v.val = 0 ∨ v.val = 2 := v.property
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> decide
    have hab := (hBot ▸ hConnected) a b
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val (by simpa using hab))

private theorem star_disjoint_subtrees :
    ∃ F : Finset (Set (Fin 4)), (starGraph (0 : Fin 4)).IsTree ∧
      (∀ S ∈ F, ((starGraph (0 : Fin 4)).induce S).Connected) ∧
      (¬ ∀ S ∈ F, ∀ R ∈ F, (S ∩ R).Nonempty) ∧
      ¬ ∃ v, ∀ S ∈ F, v ∈ S := by
  classical
  let A : Set (Fin 4) := {0}
  let B : Set (Fin 4) := {2}
  let F : Finset (Set (Fin 4)) := {A, B}
  have hA : A ∈ F := by simp [F]
  have hB : B ∈ F := by simp [F]
  have hDisjoint : ¬ (A ∩ B).Nonempty := by
    rintro ⟨v, hvA, hvB⟩
    simp only [A, B, Set.mem_singleton_iff] at hvA hvB
    exact (by decide : (0 : Fin 4) ≠ 2) (hvA.symm.trans hvB)
  refine ⟨F, isTree_starGraph 0, ?_, fun h ↦ hDisjoint (h A hA B hB), ?_⟩
  · intro S hS
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · change ((starGraph (0 : Fin 4)).induce ({0} : Set (Fin 4))).Connected
      exact Connected.of_subsingleton
    · change ((starGraph (0 : Fin 4)).induce ({2} : Set (Fin 4))).Connected
      exact Connected.of_subsingleton
  · rintro ⟨v, hv⟩
    exact hDisjoint ⟨v, hv A hA, hv B hB⟩
