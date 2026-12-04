/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Tree.BinaryTreePartition
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fin.VecNotation

/-! # Tests for binary tree partitions on indexed weights -/

namespace BinaryTreePartitionTest

open BinaryTreePartition

example (w : Fin 0 → ℕ) : ¬ HasPartition w := fun ⟨_, r, _⟩ ↦ Fin.elim0 r

example (w : Fin 1 → ℕ) : HasPartition w := by
  refine ⟨⊥, 0, Digraph.isRootedTree_iff.mpr ⟨by simp, ?_, ?_⟩, fun _ ↦ Or.inl (by simp)⟩
  · exact fun v hv ↦ (hv (Subsingleton.elim v 0)).elim
  · intro v
    rw [Subsingleton.elim v 0]

example {V A : Type*} [Fintype V] [AddCommMonoid A] (w : V → A) (n : ℕ)
    (hn : Fintype.card V = 2 * n) : ¬ HasPartition w := by
  intro h
  obtain ⟨Z, _, hZ⟩ := h.exists_conflictFree
  omega

private def nested : Finset (Fin 5 × Finset (Fin 5)) := {(0, {1, 2}), (1, {3, 4})}

private theorem nested_ok : ConflictFree ![3, 2, 1, 1, 1] nested := by
  simp [ConflictFree, IsTriangle, nested, Set.InjOn, Set.PairwiseDisjoint, Set.Pairwise,
    Function.onFun, Finset.disjoint_left]

example : HasPartition ![3, 2, 1, 1, 1] := by
  apply (hasPartition_iff_exists_conflictFree (by decide : ∀ v, 0 < ![3, 2, 1, 1, 1] v)).2
  exact ⟨nested, nested_ok, by decide⟩

private def zeroWeights : Fin 5 → ℕ := ![3, 1, 1, 0, 0]

private def cyclic : Finset (Fin 5 × Finset (Fin 5)) := {(1, {2, 3}), (2, {1, 4})}

example : ConflictFree zeroWeights cyclic ∧ Fintype.card (Fin 5) = 2 * cyclic.card + 1 := by
  refine ⟨?_, by decide⟩
  simp [ConflictFree, IsTriangle, zeroWeights, cyclic, Set.InjOn, Set.PairwiseDisjoint,
    Set.Pairwise, Function.onFun, Finset.disjoint_left]

example : ¬ (toDigraph cyclic).IsAcyclic := by
  intro h
  exact h 1 ((Relation.TransGen.single (show (toDigraph cyclic).Adj 1 2 from
    ⟨(1, {2, 3}), by simp [cyclic], rfl, by simp⟩)).tail
      (show (toDigraph cyclic).Adj 2 1 from ⟨(2, {1, 4}), by simp [cyclic], rfl, by simp⟩))

-- No other digraph can repair this example: the index of weight three must be isolated.
private theorem noPartition_zeroWeights : ¬ HasPartition zeroWeights := by
  rintro ⟨G, r, hr, hb⟩
  have arith : ∀ p a b : Fin 5, p ≠ a → p ≠ b → a ≠ b → zeroWeights p =
      zeroWeights a + zeroWeights b → p ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 := by decide
  have isolated {p v : Fin 5} (he : G.Adj p v) : p ≠ 0 ∧ v ≠ 0 := by
    obtain hl | ⟨a, b, hab, hc, hw⟩ := hb p
    · exact (hl v he).elim
    have hpa : p ≠ a := fun hh ↦ hr.1.irrefl p ((hc p).mpr (Or.inl hh))
    have hpb : p ≠ b := fun hh ↦ hr.1.irrefl p ((hc p).mpr (Or.inr hh))
    obtain ⟨hp, ha, hbb⟩ := arith p a b hpa hpb hab hw
    obtain rfl | rfl := (hc v).mp he
    · exact ⟨hp, ha⟩
    · exact ⟨hp, hbb⟩
  have root : r = 0 := by
    by_contra hn
    obtain ⟨p, hp, _⟩ := hr.2.2.1 0 (Ne.symm hn)
    exact (isolated hp).2 rfl
  subst r
  obtain h | ⟨v, hv, _⟩ := (hr.2.2.2 1).cases_head
  · exact (by decide : (0 : Fin 5) ≠ 1) h
  · exact (isolated hv).1 rfl

end BinaryTreePartitionTest
