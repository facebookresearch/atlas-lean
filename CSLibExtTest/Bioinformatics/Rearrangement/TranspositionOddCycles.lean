/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.TranspositionOddCycles

/-!
# Sorting by transpositions: odd-cycle lower bound tests

The reverse permutation `321`, framed as `[0, 3, 2, 1, 4]`, has two alternating cycles with two
black edges each and no odd cycle, so the odd-cycle lower bound rules out sorting it with one
transposition; two transpositions sort it. On the identity, the bound with `m = 0` gives at least
`n + 1` odd cycles. For `CSLibExt.Bioinformatics.Rearrangement.TranspositionOddCycles`.
-/

namespace CSLibExtTest.Bioinformatics.Rearrangement.TranspositionOddCycles

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
open WantedExt.Biology.ComputationalBiology.TranspositionWanted

-- A black edge whose successor's successor is itself lies on a cycle with two black edges.
private theorem cycleOf_card_of_pair {n a b : ℕ} {p : List ℕ}
    (ha : a ∈ Finset.Icc 1 (n + 1)) (hb : b ∈ Finset.Icc 1 (n + 1)) (hne : a ≠ b)
    (hab : cycleSucc p a = b) (hba : cycleSucc p b = a) : (cycleOf n p a).card = 2 := by
  classical
  have orbit (t : ℕ) : (cycleSucc p)^[t] a = a ∨ (cycleSucc p)^[t] a = b := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr ((congrArg (cycleSucc p) h).trans hab)
      · exact Or.inl ((congrArg (cycleSucc p) h).trans hba)
  have hset : cycleOf n p a = {a, b} := by
    ext j
    simp only [cycleOf, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, t, rfl⟩
      exact orbit t
    · rintro (rfl | rfl)
      · exact ⟨ha, 0, rfl⟩
      · exact ⟨hb, 1, hab⟩
  simp [hset, hne]

-- The successor interchanges `1` with `3` and `2` with `4`, so no cycle is odd.
private theorem oddCycles_reverse_three : oddCycles 3 [0, 3, 2, 1, 4] = 0 := by
  classical
  unfold oddCycles
  by_contra hn
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hi, _, hodd⟩ := Finset.mem_filter.mp hi
  have hl := (Finset.mem_Icc.mp hi).1
  have hu := (Finset.mem_Icc.mp hi).2
  have hc : (cycleOf 3 [0, 3, 2, 1, 4] i).card = 2 := by
    have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact cycleOf_card_of_pair (b := 3) hi (Finset.mem_Icc.mpr (by decide)) (by decide) rfl rfl
    · exact cycleOf_card_of_pair (b := 4) hi (Finset.mem_Icc.mpr (by decide)) (by decide) rfl rfl
    · exact cycleOf_card_of_pair (b := 1) hi (Finset.mem_Icc.mpr (by decide)) (by decide) rfl rfl
    · exact cycleOf_card_of_pair (b := 2) hi (Finset.mem_Icc.mpr (by decide)) (by decide) rfl rfl
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem wellFormed_reverse_three (m : ℕ) : WellFormed ([0, 3, 2, 1, 4], m) := by
  dsimp only [WellFormed]
  exact ⟨by decide, by decide, rfl, rfl⟩

/-- One transposition cannot sort `[0, 3, 2, 1, 4]`: the bound would give `4 ≤ 2 · 1 + 0`. -/
example : ¬ SortingByTranspositionsFeasible ([0, 3, 2, 1, 4], 1) := fun h => by
  have := add_one_le_two_mul_add_oddCycles 3 rfl (wellFormed_reverse_three 1) h
  rw [oddCycles_reverse_three] at this
  omega

/-- Two transpositions sort `[0, 3, 2, 1, 4]`, so its transposition distance is two. -/
example : SortingByTranspositionsFeasible ([0, 3, 2, 1, 4], 2) := by
  refine ⟨[(1, 2, 3), (1, 3, 4)], by decide, ?_, rfl⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> decide

/-- With no transposition, the identity has at least `n + 1` odd cycles. -/
example (n : ℕ) : n + 1 ≤ oddCycles n (List.range (n + 2)) := by
  have hwf : WellFormed (List.range (n + 2), 0) :=
    ⟨by simp, by simp, by simp, by simp⟩
  have := add_one_le_two_mul_add_oddCycles n List.length_range hwf
    ⟨[], le_rfl, by simp, by simp⟩
  omega

end CSLibExtTest.Bioinformatics.Rearrangement.TranspositionOddCycles
