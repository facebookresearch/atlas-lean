/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Weighted hits of primary and overflow storage

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. Vadhan seeks collision-free lookup for every stored
key. This partial-coverage objective optimizes hit mass when bucket collisions and limited
overflow are permitted.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.WeightedPrimaryOverflowDictionary
open Finset
variable {B K : Type*} [Fintype B]

/-- **Storage and hit mass.** Give each bucket a finite set of retained keys. Its first
retained key needs no overflow slot. Further retained keys consume one each. The second
component adds their query weights; weights summing to one over all keys give a hit probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. Vadhan's static table insists on preserving every
key. These two statistics allow partial coverage. -/
noncomputable def ledger (w : B → K → ℝ) (S : B → Finset K) :=
  ((∑ b, ((S b).card - 1)), ∑ b, ∑ k ∈ S b,w b k)

/-- **Primary exchange does not consume overflow.** Fix a heaviest key in each finite
nonempty bucket and nonnegative query weights. From any feasible retained subsets construct
others containing the designated primaries, with no larger overflow count and at least the
old hit mass. An empty bucket allocation may acquire its primary for free. For a nonempty
allocation lacking the primary, exchanging one retained item suffices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. The source handles collisions by avoiding them. The
hit-mass domination at a fixed storage budget is derived here. -/
theorem canonical (w : B → K → ℝ) (A S : B → Finset K) (p : B → K)
    (member : ∀ b, p b ∈ A b) (top : ∀ b k, k ∈ A b → w b k ≤ w b (p b))
    (positive : ∀ b, 0 ≤ w b (p b)) (sub : ∀ b, S b ⊆ A b) :
    ∃ T : B → Finset K, (∀ b, T b ⊆ A b ∧ p b ∈ T b) ∧
      (ledger w T).1 ≤ (ledger w S).1 ∧ (ledger w S).2 ≤ (ledger w T).2 := by
  classical
  have localChoice b : ∃ t : Finset K, (t ⊆ A b ∧ p b ∈ t) ∧ t.card-1 ≤ (S b).card-1 ∧
      (∑ k ∈ S b,w b k) ≤ ∑ k ∈ t,w b k := by
    by_cases inside : p b ∈ S b
    · exact ⟨S b,⟨sub b,inside⟩,le_rfl,le_rfl⟩
    by_cases non : (S b).Nonempty
    · obtain ⟨i,hi⟩ := non; let t := insert (p b) ((S b).erase i)
      have no : p b ∉ (S b).erase i := fun h ↦ inside (mem_of_mem_erase h)
      have sz := card_pos.mpr ⟨i,hi⟩
      refine ⟨t,⟨insert_subset (member b) ((erase_subset ..).trans (sub b)),
        mem_insert_self ..⟩,?_,?_⟩
      · dsimp [t]; rw [card_insert_of_notMem no,card_erase_of_mem hi]; omega
      · dsimp [t]; rw [sum_insert no]; have z := sum_erase_add (S b) (w b) hi
        linarith [top b i (sub b hi)]
    · have eq := not_nonempty_iff_eq_empty.mp non
      exact ⟨{p b},by simp [member,eq,positive]⟩
  choose T h using localChoice
  exact ⟨T,fun b ↦ (h b).1,sum_le_sum (fun b _ ↦ (h b).2.1),sum_le_sum (fun b _ ↦ (h b).2.2)⟩

/-- **The residual cache is a global top-weight selection.** Once all primaries are
installed, order the remaining candidate keys across all finite buckets. Any legal residual
set of exactly $k$ keys is optimal iff it never omits a strictly heavier candidate than one
it keeps. This compares the residual contribution alone because the primary hit mass is
fixed. With nonnegative weights, using all available slots up to the number of candidates
cannot hurt; equal weights can give several solutions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. The dictionary example does not choose which hits
to sacrifice. This exact exchange test describes the overflow optimization after the primary
reduction. -/
theorem overflow {J : Type*} [DecidableEq J] (A T : Finset J) (w : J → ℝ) (sub : T ⊆ A) :
    (∀ U ⊆ A, U.card=T.card → (∑ i ∈ U,w i) ≤ ∑ i ∈ T,w i) ↔
      ∀ i ∈ T, ∀ j ∈ A \ T,w j ≤ w i := by
  classical
  constructor
  · intro h i hi j hj; obtain ⟨ja,jt⟩ := mem_sdiff.mp hj
    let U := insert j (T.erase i); have no : j ∉ T.erase i := fun g ↦ jt (mem_of_mem_erase g)
    have sz : U.card=T.card := by
      dsimp [U]; rw [card_insert_of_notMem no,card_erase_of_mem hi]
      have := card_pos.mpr ⟨i,hi⟩; omega
    have z := h U (insert_subset ja ((erase_subset ..).trans sub)) sz
    dsimp [U] at z; rw [sum_insert no] at z; linarith [sum_erase_add T w hi]
  · intro h U ua sz; let L := U \ T; let R := T \ U
    have size : L.card=R.card := card_sdiff_comm sz
    have comp : (∑ i ∈ L,w i) ≤ ∑ i ∈ R,w i := by
      by_cases n : R.Nonempty
      · obtain ⟨i,hi,lo⟩ := R.exists_min_image w n
        have x := sum_le_sum (s := L) (fun j hj ↦ h i (mem_sdiff.mp hi).1 j
          (mem_sdiff.mpr ⟨ua (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩))
        have y := sum_le_sum (s := R) fun j hj ↦ lo j hj
        simp only [sum_const,nsmul_eq_mul,size] at x y; exact x.trans y
      · have emp := not_nonempty_iff_eq_empty.mp n
        have l : L=∅ := card_eq_zero.mp (by rw [size,emp,card_empty])
        simp [l,emp]
    have l := sum_sdiff (f := w) (inter_subset_left : U ∩ T ⊆ U)
    have r := sum_sdiff (f := w) (inter_subset_right : U ∩ T ⊆ T)
    simp only [sdiff_inter_self_left,sdiff_inter_self_right] at l r; dsimp [L,R] at comp; linarith

end MathlibExt.Combinatorics.WeightedPrimaryOverflowDictionary
