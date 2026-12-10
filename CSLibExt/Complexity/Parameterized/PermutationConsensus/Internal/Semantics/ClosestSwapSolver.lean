/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestRelativeSolver

/-! # Closest Swap Solver -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

lemma moveCount_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) :
    moveCount p⁻¹ = moveCount p := by
  simp only [moveCount_eq_cycleType,cycleType_inv]

lemma wellFormed_permWords {n : ℕ} (p : Perm (Fin n)) (ps : List (Perm (Fin n))) :
    wellFormed (permWord p :: ps.map permWord) = true := by
  simp only [wellFormed,length_permWord,List.all_eq_true,decide_eq_true_eq]
  intro x hx
  obtain rfl | hx := List.mem_cons.mp hx
  · exact permWord_perm p
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact permWord_perm q

private lemma permWord_congr {n m : ℕ} (h : n = m) (p : Perm (Fin n)) :
    permWord ((finCongr h).permCongr p) = permWord p := by
  subst m
  rfl

lemma accepts_swap_iff_relative {n : ℕ} (p : Perm (Fin n)) (ps : List (Perm (Fin n))) (d : ℕ) :
    accepts (.moves .swap) .closest none (permWord p :: ps.map permWord,d) = true ↔
      solveRelative false d (ps.map (fun q => p⁻¹*q)) = true := by
  rw [accepts_closest_iff_center .swap d (wellFormed_permWords p ps),solveRelative_correct]
  -- The degree in the left-hand existence comes from the first stored row.
  have hc (v : Perm (Fin n)) :
      (∀ y ∈ permWord p :: ps.map permWord, within (.moves .swap) (permWord v) y d = true) ↔
      moveCount (p⁻¹*v) ≤ d ∧ ∀ q ∈ ps, moveCount (v⁻¹*q) ≤ d := by
    have hsym : moveCount (p⁻¹*v) = moveCount (v⁻¹*p) := by
      simpa only [mul_inv_rev, inv_inv] using moveCount_inv (v⁻¹*p)
    constructor
    · intro h
      refine ⟨?_, fun q hq => (within_swap_moveCount v q d).mp
        (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,hq,rfl⟩)))⟩
      rw [hsym]
      exact (within_swap_moveCount v p d).mp (h _ List.mem_cons_self)
    · rintro ⟨h0,hall⟩ y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · apply (within_swap_moveCount v p d).mpr
        rwa [hsym] at h0
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hmem
        exact (within_swap_moveCount v q d).mpr (hall q hq)
  have ht : ∀ v : Perm (Fin (permWord p).length), ∀ h : (permWord p).length = n,
      (∀ y ∈ permWord p :: ps.map permWord, within (.moves .swap) (permWord v) y d = true) ↔
      (∀ y ∈ permWord p :: ps.map permWord,
        within (.moves .swap) (permWord ((finCongr h).permCongr v)) y d = true) := by
    intro v h
    rw [permWord_congr]
  constructor
  · rintro ⟨v,hv⟩
    let v' := (finCongr (length_permWord p)).permCongr v
    have h := (hc v').mp ((ht v (length_permWord p)).mp hv)
    refine ⟨p⁻¹*v',h.1, by simp, ?_⟩
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    simpa only [mul_inv_rev,inv_inv,mul_assoc, mul_inv_cancel_left] using h.2 q hq
  · rintro ⟨s,hs,_,hall⟩
    let e := (finCongr (length_permWord p)).permCongr
    refine ⟨e.symm (p*s), (ht _ (length_permWord p)).mpr ?_⟩
    change ∀ y ∈ permWord p :: ps.map permWord,
      within (.moves .swap) (permWord (e (e.symm (p*s)))) y d = true
    rw [Equiv.apply_symm_apply, hc]
    refine ⟨by rwa [inv_mul_cancel_left], fun q hq => ?_⟩
    rw [mul_inv_rev, mul_assoc]
    exact hall _ (List.mem_map.mpr ⟨q,hq,rfl⟩)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
