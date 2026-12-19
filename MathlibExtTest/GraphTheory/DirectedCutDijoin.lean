/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.DirectedCutDijoin

/-! # Directed-cut covers of a transitively oriented triangle -/

namespace MathlibExtTest.Dijoin
open MathlibExt.GraphTheory.DirectedCutDijoinWanted Relation

private def triangle : Digraph (Fin 3) := ⟨(· < ·)⟩

private lemma connected : IsWeaklyConnected triangle := by
  intro i j
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact .single (.inl lt)
  · exact .refl
  · exact .single (.inr gt)

-- The long arc 0 → 2 meets every directed cut. Its contraction leaves vertex 1 separate.
example :
    let J : Set (Fin 3 × Fin 3) := {(0, 2)}
    IsDijoin triangle J ∧ IsStronglyConnected (contract triangle J) := by
  intro J
  have sub : J ⊆ arcSet triangle := by rintro a rfl; exact (by decide : (0 : Fin 3) < 2)
  obtain ⟨rev, contracted⟩ :=
    dijoin_iff_stronglyConnected_addReverse_contract triangle J sub connected
  have strong : IsStronglyConnected (addReverse triangle J) := by
    intro i j
    have first : ReflTransGen (addReverse triangle J).Adj i 2 := by
      rcases eq_or_lt_of_le (Fin.le_last i) with e | lt
      · exact e ▸ ReflTransGen.refl
      · exact .single (.inl lt)
    have last : ReflTransGen (addReverse triangle J).Adj 0 j := by
      rcases eq_or_lt_of_le (Fin.zero_le j) with e | lt
      · rw [← e]
      · exact .single (.inl lt)
    exact (first.tail (Or.inr rfl)).trans last
  exact ⟨rev.mpr strong, contracted.mp (rev.mpr strong)⟩

-- In contrast, 0 → 1 misses the shore {2}, so neither operation yields strong connectivity.
example :
    let J : Set (Fin 3 × Fin 3) := {(0, 1)}
    ¬ IsStronglyConnected (addReverse triangle J) ∧
      ¬ IsStronglyConnected (contract triangle J) := by
  intro J
  have sub : J ⊆ arcSet triangle := by rintro a rfl; exact (by decide : (0 : Fin 3) < 1)
  obtain ⟨rev, contracted⟩ :=
    dijoin_iff_stronglyConnected_addReverse_contract triangle J sub connected
  have shore : IsDicutShore triangle {2} := by
    refine ⟨⟨2, by simp⟩, by decide, ?_, ⟨0, by decide, 2, by simp, (by decide : (0 : Fin 3) < 2)⟩⟩
    intro u hu v _; rw [Finset.mem_singleton.mp hu]; exact (Fin.le_last v).not_gt
  have miss : ¬ IsDijoin triangle J := by
    intro h; obtain ⟨p, hp, _, hend, _⟩ := h.2 {2} shore
    have e : p = (0, 1) := hp; rw [e] at hend
    exact (by decide : (1 : Fin 3) ∉ ({2} : Finset _)) hend
  exact ⟨miss ∘ rev.mpr, miss ∘ contracted.mpr⟩

-- The entering-arc set needs a finite shore, not finitely many ambient vertices.
example : dicut (⟨fun i j : ℕ => j = i + 1⟩ : Digraph ℕ) {1} = {(0, 1)} := by
  ext ⟨i, j⟩
  change (i ∉ ({1} : Finset ℕ) ∧ j ∈ ({1} : Finset ℕ) ∧ j = i + 1) ↔ (i, j) = (0, 1)
  simp only [Finset.mem_singleton, Prod.mk.injEq]; omega

end MathlibExtTest.Dijoin
