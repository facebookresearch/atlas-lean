/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NetworkCoordination
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.NetworkCoordination

open MathlibExt.GameTheory.NetworkCoordination

private theorem neighbors_false : (⊤ : SimpleGraph Bool).neighborFinset false = {true} := by
  ext b
  cases b <;> simp

private theorem degree_false : (⊤ : SimpleGraph Bool).degree false = 1 := by
  rw [SimpleGraph.degree, neighbors_false, Finset.card_singleton]

private theorem adopters_singleton (b : Bool) :
    neighborAdopters (⊤ : SimpleGraph Bool) {b} false = if b then 1 else 0 := by
  classical
  unfold neighborAdopters
  rw [neighbors_false]
  cases b
  · simp
  · simp only [ite_true]
    apply Finset.card_eq_one.mpr
    exact ⟨true, by ext w; simp⟩

/-- At degree one with no adopting neighbor, a positive matching payoff for `false`
prevents adoption from being a best response. -/
example : ¬ (game (⊤ : SimpleGraph Bool) (1 / 2)).IsBestResponse false (fun _ => false) true := by
  rw [isBestResponse_true_iff, degree_false]
  simp [neighborAdopters]

/-- With one adopting neighbor at degree one, adoption is a best response even at the tie `q=1`. -/
example : (game (⊤ : SimpleGraph Bool) 1).IsBestResponse false (fun b => b) true := by
  rw [isBestResponse_true_iff, degree_false]
  have hs : {w : Bool | w = true} = {true} := by ext w; simp
  rw [hs]
  norm_num [adopters_singleton]

/-- A seed can stay adopted even when the nonprogressive best-response update would remove it. -/
example : false ∈ progressiveStep (⊤ : SimpleGraph Bool) (1 / 2) ({false} : Set Bool) ∧
    false ∉ bestResponseStep (⊤ : SimpleGraph Bool) (1 / 2) ({false} : Set Bool) := by
  constructor
  · exact Or.inl (Set.mem_singleton _)
  · change ¬ (1 / 2 : ℝ) * (⊤ : SimpleGraph Bool).degree false ≤
      neighborAdopters (⊤ : SimpleGraph Bool) {false} false
    norm_num [degree_false, adopters_singleton]

/-- Two players can start at different adoption times. One seeded player suffices here. -/
example : IsContagious (⊤ : SimpleGraph Bool) 1 ({true} : Set Bool) := by
  apply (isContagious_iff_eventually_adopts _ _ _).mpr
  intro b
  cases b
  · refine ⟨1, Or.inr ?_⟩
    change (1 : ℝ) * (⊤ : SimpleGraph Bool).degree false ≤
      neighborAdopters (⊤ : SimpleGraph Bool) {true} false
    norm_num [degree_false, adopters_singleton]
  · exact ⟨0, Set.mem_singleton _⟩

/-- The path `0 - 1 - 2`. -/
private def path3 : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

private instance : DecidableRel path3.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

private theorem neighbors_one : path3.neighborFinset 1 = {0, 2} := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  decide

private theorem neighbors_two : path3.neighborFinset 2 = {1} := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  decide

/-- Starting from vertex 0 at `q = 1/2`, the far end of the path needs two rounds. -/
example : (2 : Fin 3) ∉ adoptersAfter path3 (1 / 2) ({0} : Set (Fin 3)) 1 ∧
    (2 : Fin 3) ∈ adoptersAfter path3 (1 / 2) ({0} : Set (Fin 3)) 2 := by
  have h1 : (1 : Fin 3) ∈ adoptersAfter path3 (1 / 2) ({0} : Set (Fin 3)) 1 := by
    refine Or.inr ?_
    change (1 / 2 : ℝ) * path3.degree 1 ≤ neighborAdopters path3 {0} 1
    have hd : path3.degree 1 = 2 := by
      rw [SimpleGraph.degree, neighbors_one]
      decide
    have hn : neighborAdopters path3 {0} 1 = 1 := by
      unfold neighborAdopters
      rw [neighbors_one, Finset.filter_insert, Finset.filter_singleton]
      simp
    norm_num [hd, hn]
  have hd : path3.degree 2 = 1 := by
    rw [SimpleGraph.degree, neighbors_two, Finset.card_singleton]
  constructor
  · rintro (h | h)
    · change (2 : Fin 3) = 0 at h
      exact absurd h (by decide)
    · change (1 / 2 : ℝ) * path3.degree 2 ≤ neighborAdopters path3 {0} 2 at h
      have hn : neighborAdopters path3 {0} 2 = 0 := by
        unfold neighborAdopters
        rw [neighbors_two]
        simp
      norm_num [hd, hn] at h
  · refine Or.inr ?_
    change (1 / 2 : ℝ) * path3.degree 2 ≤
      neighborAdopters path3 (adoptersAfter path3 (1 / 2) ({0} : Set (Fin 3)) 1) 2
    have hn : neighborAdopters path3 (adoptersAfter path3 (1 / 2) ({0} : Set (Fin 3)) 1) 2 = 1 := by
      unfold neighborAdopters
      rw [neighbors_two, Finset.filter_singleton]
      simp only [h1, ↓reduceIte, Finset.card_singleton]
    norm_num [hd, hn]

/-- In a finite game everyone can be seeded, so the normalized threshold is one. -/
example : contagionThreshold (⊤ : SimpleGraph Bool) = 1 := by
  unfold contagionThreshold
  apply le_antisymm
  · apply Real.sSup_le
    · intro _ h
      exact h.1.2
    · norm_num
  · apply le_csSup
    · exact ⟨1, fun _ h => h.1.2⟩
    · refine ⟨⟨zero_le_one, le_rfl⟩, Finset.univ, ?_⟩
      exact (isContagious_iff_eventually_adopts _ _ _).mpr fun b => ⟨0, Finset.mem_univ b⟩

end MathlibExtTest.GameTheory.NetworkCoordination
