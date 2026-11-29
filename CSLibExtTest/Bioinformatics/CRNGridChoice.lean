/-
Copyright (c) Meta Platforms, Inc. and affiliates.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CSLibExt.Bioinformatics.CRNGridChoice
public meta import CSLibExt.Bioinformatics.CRNGridChoice

@[expose] public section

namespace Cslib.Bioinformatics.CRNGridChoice

instance : NeZero 3 := ⟨by norm_num⟩

instance : NeZero 2 := ⟨by norm_num⟩

/-- Test vector `![1, 0, 1]` on `Fin 3`. -/
def testA : Fin 3 → ℝ := ![1, 0, 1]

/-- Every entry of `testA` is nonnegative. -/
theorem testA_nonneg : ∀ r : Fin 3, 0 ≤ testA r := by
  intro r
  fin_cases r
  · show (0:ℝ) ≤ 1; norm_num
  · show (0:ℝ) ≤ 0; norm_num
  · show (0:ℝ) ≤ 1; norm_num

/-- Prefix of `testA` at `0` equals `0`. -/
theorem prefix_test_zero : «prefix» testA 0 = 0 := prefix_zero testA

/-- Prefix of `testA` at `1` equals `1`. -/
theorem prefix_test_one : «prefix» testA 1 = 1 := by
  have hk : 0 < 3 := by norm_num
  have hv : testA ⟨0, hk⟩ = 1 := rfl
  show «prefix» testA (0 + 1) = 1
  rw [prefix_succ testA hk, prefix_zero, hv, zero_add]

/-- Prefix of `testA` at `2` equals `1`. -/
theorem prefix_test_two : «prefix» testA 2 = 1 := by
  have hk : 1 < 3 := by norm_num
  have hv : testA ⟨1, hk⟩ = 0 := rfl
  show «prefix» testA (1 + 1) = 1
  rw [prefix_succ testA hk, prefix_test_one, hv, add_zero]

/-- Prefix of `testA` at `3` equals `2`. -/
theorem prefix_test_three : «prefix» testA 3 = 2 := by
  have hk : 2 < 3 := by norm_num
  have hv : testA ⟨2, hk⟩ = 1 := rfl
  show «prefix» testA (2 + 1) = 2
  rw [prefix_succ testA hk, prefix_test_two, hv]
  norm_num

/-- Total mass of `testA` equals `2`. -/
theorem testA_sum : ∑ r, testA r = 2 := by
  have h := (prefix_total testA).symm
  rw [prefix_test_three] at h
  exact h

/-- Total mass of `testA` is positive. -/
theorem testA_pos : 0 < ∑ r, testA r := by
  rw [testA_sum]
  norm_num

/-- Tie case: grid point `1/2` selects index `0` at threshold `1`. -/
theorem select_tie :
    select testA testA_nonneg (⟨0, by norm_num⟩ : Fin (2 ^ 1)) = 0 := by
  rw [select_eq_iff testA testA_nonneg _ 0 testA_pos]
  constructor
  · show «prefix» testA 0
        < gridPoint 1 (⟨0, by norm_num⟩ : Fin (2 ^ 1)) * ∑ r, testA r
    rw [prefix_zero, testA_sum]
    simp only [gridPoint]
    norm_num
  · show gridPoint 1 (⟨0, by norm_num⟩ : Fin (2 ^ 1)) * ∑ r, testA r
        ≤ «prefix» testA 1
    rw [prefix_test_one, testA_sum]
    simp only [gridPoint]
    norm_num

/-- Endpoint case: grid point `1` selects index `2`. -/
theorem select_endpoint :
    select testA testA_nonneg (⟨1, by norm_num⟩ : Fin (2 ^ 1)) = 2 := by
  rw [select_eq_iff testA testA_nonneg _ 2 testA_pos]
  constructor
  · show «prefix» testA 2
        < gridPoint 1 (⟨1, by norm_num⟩ : Fin (2 ^ 1)) * ∑ r, testA r
    rw [prefix_test_two, testA_sum]
    simp only [gridPoint]
    norm_num
  · show gridPoint 1 (⟨1, by norm_num⟩ : Fin (2 ^ 1)) * ∑ r, testA r
        ≤ «prefix» testA 3
    rw [prefix_test_three, testA_sum]
    simp only [gridPoint]
    norm_num

/-- The grid law on `testA` with `b = 1` is `![1/2, 0, 1/2]`. -/
theorem gridLaw_test :
    gridLaw (b := 1) testA testA_nonneg = ![1/2, 0, 1/2] := by
  have huniv : (Finset.univ : Finset (Fin (2 ^ 1)))
      = {⟨0, by norm_num⟩, ⟨1, by norm_num⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_iff]
    have hi2 : i.val < 2 := by simpa using i.isLt
    have hi0 : 0 ≤ i.val := Nat.zero_le _
    have h01 : i.val = 0 ∨ i.val = 1 := by omega
    rcases h01 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have stie0 : select testA testA_nonneg (0 : Fin (2 ^ 1)) = 0 := select_tie
  have send1 : select testA testA_nonneg (1 : Fin (2 ^ 1)) = 2 := select_endpoint
  funext j
  fin_cases j
  · simp only [gridLaw_eq_card_div testA testA_nonneg _ testA_pos, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, stie0, send1]
  · simp only [gridLaw_eq_card_div testA testA_nonneg _ testA_pos, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, stie0, send1]
  · simp only [gridLaw_eq_card_div testA testA_nonneg _ testA_pos, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, stie0, send1]

/-- Test vector `![1, 2]` on `Fin 2`. -/
def testB : Fin 2 → ℝ := ![1, 2]

/-- Every entry of `testB` is nonnegative. -/
theorem testB_nonneg : ∀ r : Fin 2, 0 ≤ testB r := by
  intro r
  fin_cases r
  · show (0:ℝ) ≤ 1; norm_num
  · show (0:ℝ) ≤ 2; norm_num

/-- Prefix of `testB` at `1` equals `1`. -/
theorem testB_prefix_one : «prefix» testB 1 = 1 := by
  have hk : 0 < 2 := by norm_num
  have hv : testB ⟨0, hk⟩ = 1 := rfl
  show «prefix» testB (0 + 1) = 1
  rw [prefix_succ testB hk, prefix_zero, hv, zero_add]

/-- Prefix of `testB` at `2` equals `3`. -/
theorem testB_prefix_two : «prefix» testB 2 = 3 := by
  have hk : 1 < 2 := by norm_num
  have hv : testB ⟨1, hk⟩ = 2 := rfl
  show «prefix» testB (1 + 1) = 3
  rw [prefix_succ testB hk, testB_prefix_one, hv]
  norm_num

/-- Total mass of `testB` is positive. -/
theorem testB_pos : 0 < ∑ r, testB r := by
  have h : ∑ r, testB r = «prefix» testB 2 := (prefix_total testB).symm
  rw [h, testB_prefix_two]
  norm_num

/-- With `b = 0`, the single grid point selects the last positive index. -/
theorem select_b0 :
    select testB testB_nonneg (⟨0, by norm_num⟩ : Fin (2 ^ 0)) = 1 := by
  have hsum : ∑ r, testB r = 3 := by
    have h := (prefix_total testB).symm
    rw [testB_prefix_two] at h
    exact h
  rw [select_eq_iff testB testB_nonneg _ 1 testB_pos]
  constructor
  · show «prefix» testB 1
        < gridPoint 0 (⟨0, by norm_num⟩ : Fin (2 ^ 0)) * ∑ r, testB r
    rw [testB_prefix_one, hsum]
    simp only [gridPoint]
    norm_num
  · show gridPoint 0 (⟨0, by norm_num⟩ : Fin (2 ^ 0)) * ∑ r, testB r
        ≤ «prefix» testB 2
    rw [testB_prefix_two, hsum]
    simp only [gridPoint]
    norm_num

#print axioms select_eq_iff

#print axioms card_select_eq_floor_sub

#print axioms sum_gridLaw

end Cslib.Bioinformatics.CRNGridChoice

end
