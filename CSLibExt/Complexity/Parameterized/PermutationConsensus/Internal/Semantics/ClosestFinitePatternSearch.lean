/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestCostTable
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestOrderedCompletion

/-! # Closest Finite Pattern Search -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm Function

-- The target fixes all dummy labels. On a filled support, adding those
-- labels does not change the exact distance from the candidate to the target.
lemma assignmentCost_full_real {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a : Perm β) (q : Perm α) (e : β ↪ α) :
    assignmentCost a (q.viaEmbedding Embedding.inl) (full e) e (compatible_full e) =
      moveCount ((a.viaEmbedding e)⁻¹*q) := by
  let s : β ↪ α ⊕ β := labelEmbedding (full e) e (compatible_full e)
  let f : α ↪ α ⊕ β := Embedding.inl
  have h (i : β) : s i = f (e i) := rfl
  have he : a.viaEmbedding s = (a.viaEmbedding e).viaEmbedding f := by
    ext x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hx
      rw [viaEmbedding_apply]
      by_cases hy : y ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hy
        rw [← h, viaEmbedding_apply, viaEmbedding_apply, h]
      · rw [viaEmbedding_apply_of_notMem _ _ _ hy, viaEmbedding_apply_of_notMem]
        rintro ⟨i,hi⟩
        exact hy ⟨i, f.injective ((h i).symm.trans hi)⟩
    · have hs : x ∉ Set.range s := by rintro ⟨i,hi⟩; exact hx ⟨e i,(h i).symm.trans hi⟩
      rw [viaEmbedding_apply_of_notMem _ _ _ hs, viaEmbedding_apply_of_notMem _ _ _ hx]
  calc
    moveCount ((a.viaEmbedding s)⁻¹ * q.viaEmbedding f) =
        moveCount (viaEmbeddingHom f ((a.viaEmbedding e)⁻¹*q)) := by
      rw [he, map_mul, map_inv, viaEmbeddingHom_apply, viaEmbeddingHom_apply]
    _ = moveCount ((a.viaEmbedding e)⁻¹*q) := moveCount_viaEmbedding _ f

section Concrete

variable {n k : ℕ}

abbrev Partial (n k : ℕ) := Fin k → Option (Fin n)

def realChoices (p : Partial n k) (B : Perm (Fin n ⊕ Fin k)) : List (Fin k × Fin n) :=
  ((List.finRange k).filter fun i => (p i).isNone) ×ˢ
    ((List.finRange n).filter fun v => decide (B (Sum.inl v) ≠ Sum.inl v))

lemma mem_realChoices (p : Partial n k) (B : Perm (Fin n ⊕ Fin k)) (i : Fin k) (v : Fin n) :
    (i,v) ∈ realChoices p B ↔ p i = none ∧ B (Sum.inl v) ≠ Sum.inl v := by
  simp [realChoices, Option.isNone_iff_eq_none]

lemma length_realChoices_le (p : Partial n k) (B : Perm (Fin n ⊕ Fin k)) :
    (realChoices p B).length ≤ k * (2 * moveCount B) := by
  let xs := (List.finRange n).filter fun v => decide (B (Sum.inl v) ≠ Sum.inl v)
  have hnodup : xs.Nodup := (List.nodup_finRange _).filter _
  have hset : xs.toFinset = realSupport B := by
    ext i
    simp [xs, mem_realSupport]
  have h₁ : xs.length = (realSupport B).card :=
    (List.toFinset_card_of_nodup hnodup).symm.trans (congrArg Finset.card hset)
  have h₂ : (realSupport B).card ≤ 2 * moveCount B := by
    have hs : (realSupport B).map (Embedding.inl : Fin n ↪ (Fin n ⊕ Fin k)) ⊆ B.support := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
      exact mem_support.mpr ((mem_realSupport _ _).mp hj)
    exact (by simpa only [Finset.card_map] using Finset.card_le_card hs :
      (realSupport B).card ≤ B.support.card).trans (support_card_le_twice_moveCount B)
  rw [realChoices, List.length_product]
  change _ * xs.length ≤ _
  rw [h₁]
  have hK := List.length_filter_le (fun i : Fin k => (p i).isNone) (List.finRange k)
  rw [List.length_finRange] at hK
  exact Nat.mul_le_mul hK h₂

abbrev extendTarget (q : Perm (Fin n)) : Perm (Fin n ⊕ Fin k) :=
  Equiv.sumCongr q (Equiv.refl (Fin k))

def finitePatternSearch (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (fuel : ℕ) (p : Partial n k) : Bool :=
  patternSearch (qs.map extendTarget) realChoices
    (fun u => (fillIncreasing n (partialValues u) 0).isSome)
    (fun u B => decide (rad < tableCost a u B)) fuel p

lemma finitePatternSearch_eq_true_iff (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (fuel : ℕ) (p : Partial n k) (h : (freeSlots p).card ≤ fuel) :
    finitePatternSearch a rad qs fuel p = true ↔
      ∃ e : Fin k ↪o Fin n, Compatible p e.toEmbedding ∧
        ∀ q ∈ qs, moveCount ((a.viaEmbedding e.toEmbedding)⁻¹*q) ≤ rad := by
  let Good (r : Fin k ↪ Fin n) := ∃ e : Fin k ↪o Fin n, e.toEmbedding = r
  have hC (u : Partial n k) : (fillIncreasing n (partialValues u) 0).isSome = true ↔
      ∃ r, Compatible u r ∧ Good r := by
    rw [canComplete_ordered_iff]
    constructor
    · rintro ⟨e,he⟩
      exact ⟨e.toEmbedding,he,show Good e.toEmbedding from ⟨e,rfl⟩⟩
    · rintro ⟨r,hr,hg⟩
      obtain ⟨e,he⟩ := hg
      exact ⟨e,he.symm ▸ hr⟩
  have hc (u : Partial n k) (B : Perm (Fin n ⊕ Fin k))
      (r : Fin k ↪ Fin n) (hr : Compatible u r) :
      decide (rad < tableCost a u B) = true ↔ rad < assignmentCost a B u r hr := by
    rw [decide_eq_true_eq, tableCost_eq a u B r hr]
  have hfix (B : Perm (Fin n ⊕ Fin k)) (hB : B ∈ qs.map extendTarget) (i : Fin k) :
      B (Sum.inr i) = Sum.inr i := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hB
    rfl
  unfold finitePatternSearch
  rw [patternSearch_eq_true_iff a rad (qs.map extendTarget) Good realChoices mem_realChoices
    _ _ hC hc hfix fuel p h]
  constructor
  · rintro ⟨r,hr,⟨e,rfl⟩,hall⟩
    refine ⟨e,hr,fun q hq => ?_⟩
    have hs := hall (extendTarget q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
    rw [extendTarget, sumCongr_refl_eq_viaEmbedding, assignmentCost_full_real] at hs
    exact hs
  · rintro ⟨e,he,hall⟩
    refine ⟨e.toEmbedding,he,⟨e,rfl⟩,?_⟩
    intro B hB
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hB
    rw [extendTarget, sumCongr_refl_eq_viaEmbedding, assignmentCost_full_real]
    exact hall q hq

end Concrete

end Cslib.Complexity.PermutationConsensus.ClosestSearch
