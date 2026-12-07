/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.RankTwoHVector
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace Matroid

private noncomputable def uniformRankTwo (n : ℕ) : Matroid (Fin n) :=
  (IndepMatroid.ofFinset Set.univ (fun F => F.card ≤ 2) (by simp)
    (fun _ _ hJ hIJ => (card_le_card hIJ).trans hJ)
    (fun I J _ hJ hIJ => by
      obtain ⟨e, heJ, heI⟩ := exists_mem_notMem_of_card_lt_card hIJ
      exact ⟨e, heJ, heI, by rw [card_insert_of_notMem heI]; omega⟩)
    (fun _ _ => Set.subset_univ _)).matroid

-- U₂,₄ has all six unordered pairs. Apply the forward direction to that actual matroid.
example : ∃ (k : ℕ) (m : Fin k → ℕ), 2 ≤ k ∧
    (∑ i, (m i : ℤ)) = 4 - (k : ℤ) ∧
    (3 : ℤ) = ((4 - 1 : ℕ).choose 2 : ℤ) - ∑ i, ((m i + 1).choose 2 : ℤ) := by
  classical
  apply (exists_rank_two_h2_iff (n := 4) (h₂ := 3)).1
  have hind (F : Finset (Fin 4)) :
      (uniformRankTwo 4).Indep (F : Set (Fin 4)) ↔ F.card ≤ 2 := by
    rw [uniformRankTwo, IndepMatroid.matroid_indep_iff]
    exact IndepMatroid.ofFinset_indep _ _ _ _ _ _
  have hindPair : (uniformRankTwo 4).Indep ({0, 1} : Set (Fin 4)) := by
    simpa using (hind {0, 1}).2 card_le_two
  refine ⟨uniformRankTwo 4, rfl, ?_, ?_, ?_⟩
  · rw [loopless_iff_forall_isNonloop]
    intro e _
    rw [← indep_singleton]
    simpa using (hind {e}).2 (by simp)
  · apply le_antisymm
    · obtain ⟨B, hB⟩ := (uniformRankTwo 4).exists_isBase
      have hsmall := (hind B.toFinset).1 (by simpa using hB.indep)
      rw [← hB.encard_eq_eRank, Set.encard_eq_coe_toFinset_card]
      exact_mod_cast hsmall
    · rw [← Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)]
      exact hindPair.encard_le_eRank
  have hsets : {F : Finset (Fin 4) | (uniformRankTwo 4).Indep (F : Set (Fin 4)) ∧
      F.card = 2} = ↑((univ : Finset (Fin 4)).powersetCard 2) := by
    ext F
    simp [hind, and_iff_right_of_imp fun h : F.card = 2 => h.le]
  rw [hsets, Set.ncard_coe_finset, card_powersetCard, card_univ, Fintype.card_fin]
  decide

-- The smallest admissible ground set has h₂ = 0 via the exact source corollary.
example : ∃ M : Matroid (Fin 2), M.E = Set.univ ∧ M.Loopless ∧ M.eRank = 2 ∧
    (0 : ℤ) = 1 - (2 : ℤ) +
      ({F : Finset (Fin 2) | M.Indep (F : Set (Fin 2)) ∧ F.card = 2}.ncard : ℤ) := by
  apply (exists_rank_two_h2_iff_of_nonneg (n := 2) (h₂ := 0) (by decide) (by decide)).2
  exact ⟨2, fun _ => 0, by simp, by simp⟩

-- Two parallel classes of size two give four independent pairs and h₂ = 1.
example : ∃ M : Matroid (Fin 4), M.E = Set.univ ∧ M.Loopless ∧ M.eRank = 2 ∧
    (1 : ℤ) = 1 - (4 : ℤ) +
      ({F : Finset (Fin 4) | M.Indep (F : Set (Fin 4)) ∧ F.card = 2}.ncard : ℤ) := by
  apply (exists_rank_two_h2_iff (n := 4) (h₂ := 1)).2
  exact ⟨2, fun _ => 1, by decide, by simp, by simp⟩

-- A one-block partition at n = 2 gives -1. The rank-two condition rules it out.
example : ¬ ∃ M : Matroid (Fin 2), M.E = Set.univ ∧ M.Loopless ∧ M.eRank = 2 ∧
    (-1 : ℤ) = 1 - (2 : ℤ) +
      ({F : Finset (Fin 2) | M.Indep (F : Set (Fin 2)) ∧ F.card = 2}.ncard : ℤ) := by
  intro h
  obtain ⟨k, m, hk, hs, hv⟩ := (exists_rank_two_h2_iff (n := 2) (h₂ := -1)).1 h
  have hnonneg : 0 ≤ ∑ i, (m i : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hk' : k = 2 := by omega
  subst k
  have hm (i : Fin 2) : m i = 0 := by
    have hle : (m i : ℤ) ≤ ∑ j, (m j : ℤ) :=
      single_le_sum (fun _ _ => Int.natCast_nonneg _) (mem_univ i)
    omega
  simp [hm] at hv

end Matroid
