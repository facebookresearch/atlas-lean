/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSwapMetric
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestOrderedPattern
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestPatternSearch

/-! # Closest Swap Correct -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

lemma permWord_perm {n : ℕ} (p : Perm (Fin n)) : (permWord p).Perm (List.range' 1 n) := by
  apply (List.perm_ext_iff_of_nodup ?_ List.nodup_range').mpr
  · intro a
    rw [permWord,List.mem_ofFn,List.mem_range'_1]
    constructor
    · rintro ⟨i, rfl⟩
      have h := (p i).isLt
      omega
    · intro ha
      let j : Fin n := ⟨a - 1, by omega⟩
      obtain ⟨i,hi⟩ := p.surjective j
      use i
      rw [hi]
      change a - 1 + 1 = a
      omega
  · rw [permWord,List.nodup_ofFn]
    intro i j hij
    change (p i).val + 1 = (p j).val + 1 at hij
    exact p.injective (Fin.ext (by omega))

lemma accepts_closest_iff_center (m : Move) (d : ℕ) {x : List ℕ} {xs : List (List ℕ)}
    (h : wellFormed (x::xs) = true) :
    accepts (.moves m) .closest none (x::xs,d) = true ↔
      ∃ p : Perm (Fin x.length), ∀ y ∈ x::xs,
        within (.moves m) (permWord p) y d = true := by
  simp only [accepts, h, Bool.true_and, List.headD_cons, List.any_eq_true,
    List.mem_permutations, fits, List.all_eq_true]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨p,rfl⟩ := exists_permWord hw
    exact ⟨p,h⟩
  · rintro ⟨p,hp⟩
    exact ⟨permWord p,permWord_perm p,hp⟩

lemma moveCount_mul_le {α : Type*} [Fintype α] [DecidableEq α] (p q : Perm α) :
    moveCount (p*q) ≤ moveCount p + moveCount q := by
  obtain ⟨ps,hp,hlp,hsp⟩ := factors_at_moveCount p
  obtain ⟨qs,hq,hlq,hsq⟩ := factors_at_moveCount q
  refine (moveCount_le_iff_swap_factors _ _).mpr ⟨ps++qs, ?_, ?_, ?_⟩
  · rw [List.prod_append,hp,hq]
  · rw [List.length_append,hlp,hlq]
  · intro t ht
    rcases List.mem_append.mp ht with he | he
    · exact hsp _ he
    · exact hsq _ he

section Relative

variable {n : ℕ}

lemma swap_radius_relative (p s q : Perm (Fin n)) (d : ℕ) :
    within (.moves .swap) (permWord (p*s)) (permWord (p*q)) d = true ↔ moveCount (s⁻¹*q) ≤ d := by
  rw [within_swap_moveCount,mul_inv_rev,mul_assoc s⁻¹,inv_mul_cancel_left]

lemma pairwise_reference_bound (d : ℕ) (s : Perm (Fin n)) (qs : List (Perm (Fin n)))
    (h0 : moveCount s ≤ d) (hs : ∀ q ∈ qs, moveCount (s⁻¹*q) ≤ d) :
    ∀ q ∈ qs, moveCount q ≤ 2*d := by
  intro q hq
  have h := moveCount_mul_le s (s⁻¹*q)
  rw [mul_inv_cancel_left] at h
  exact h.trans (by have h₂ := hs q hq; omega)

lemma swap_ordered_center_iff (d : ℕ) (qs : List (Perm (Fin n))) :
    (∃ s : Perm (Fin n), moveCount s ≤ d ∧ ∀ q ∈ qs, moveCount (s⁻¹*q) ≤ d) ↔
      ∃ (k : ℕ) (a : Perm (Fin k)) (e : Fin k ↪o Fin n), k ≤ 2*d ∧
        (∀ i, a i ≠ i) ∧ moveCount a ≤ d ∧
        ∀ q ∈ qs, moveCount ((a.viaEmbedding e.toEmbedding)⁻¹*q) ≤ d := by
  constructor
  · rintro ⟨s,hs,hall⟩
    obtain ⟨k,a,e,hk,ha,he,hcost⟩ := ordered_support_pattern_of_radius s hs
    exact ⟨k,a,e,hk,ha,hcost,by rwa [he]⟩
  · rintro ⟨k,a,e,_,_,ha,hall⟩
    exact ⟨a.viaEmbedding e.toEmbedding,by rwa [moveCount_viaEmbedding],hall⟩

end Relative

end Cslib.Complexity.PermutationConsensus.ClosestSearch
