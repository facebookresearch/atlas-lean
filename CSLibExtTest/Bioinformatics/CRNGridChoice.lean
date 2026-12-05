/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.CRNGridChoice
public meta import CSLibExt.Bioinformatics.CRNGridChoice

@[expose] public section

namespace Cslib.Bioinformatics.CRNGridChoice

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
  · simp only [gridLaw_eq_card_div testA testA_nonneg _, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, stie0, send1]
  · simp only [gridLaw_eq_card_div testA testA_nonneg _, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, stie0, send1]
  · simp only [gridLaw_eq_card_div testA testA_nonneg _, huniv]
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

/-- Headline bound at `η = 0` for `testA`. -/
theorem tvDist_testA_headline_zero :
    MathlibExt.Probability.MarkovMixing.tvDist
      (gridLaw (b := 1) testA testA_nonneg)
      (fun j => testA j / (∑ r, testA r))
      ≤ (3 : ℝ) / (2 ^ 1 : ℝ) + 0 := by
  have hrel : ∀ r : Fin 3, |testA r - testA r| ≤ (0 : ℝ) * testA r := by
    intro r
    simp
  have h := tvDist_gridLaw_approx_le (b := 1) testA testA 0 testA_nonneg
    testA_pos (by norm_num) (by norm_num) hrel
  exact h

/-- Exact total variation for `testA` with `b = 1` is `0`. -/
theorem tvDist_testA_exact :
    MathlibExt.Probability.MarkovMixing.tvDist
      (gridLaw (b := 1) testA testA_nonneg)
      (fun j => testA j / (∑ r, testA r)) = 0 := by
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two,
    gridLaw_test]
  have hnorm : (fun j : Fin 3 => testA j / (∑ r, testA r))
      = ![1 / 2, 0, 1 / 2] := by
    funext j
    fin_cases j
    · show testA 0 / (∑ r, testA r) = (1 / 2 : ℝ)
      rw [testA_sum]
      show (1 : ℝ) / 2 = 1 / 2
      norm_num
    · show testA 1 / (∑ r, testA r) = (0 : ℝ)
      rw [testA_sum]
      show (0 : ℝ) / 2 = 0
      norm_num
    · show testA 2 / (∑ r, testA r) = (1 / 2 : ℝ)
      rw [testA_sum]
      show (1 : ℝ) / 2 = 1 / 2
      norm_num
  have hp : ∀ y, testA y / (∑ r, testA r) = ![1 / 2, 0, 1 / 2] y :=
    fun y => congrFun hnorm y
  simp only [hp]
  rw [Fin.sum_univ_three]
  show ((|(1 / 2 : ℝ) - 1 / 2| + |(0 : ℝ) - 0| + |(1 / 2 : ℝ) - 1 / 2|) / 2)
    = 0
  norm_num

/-- Test vector `![1, 1]` on `Fin 2`. -/
def testC : Fin 2 → ℝ := ![1, 1]

/-- Perturbed vector `![3 / 2, 1 / 2]` on `Fin 2`. -/
noncomputable def testCp : Fin 2 → ℝ := ![3 / 2, 1 / 2]

/-- Every entry of `testC` is nonnegative. -/
theorem testC_nonneg : ∀ r : Fin 2, 0 ≤ testC r := by
  intro r
  fin_cases r
  · show (0 : ℝ) ≤ 1; norm_num
  · show (0 : ℝ) ≤ 1; norm_num

/-- Total mass of `testC` is positive. -/
theorem testC_pos : 0 < ∑ r, testC r := by
  have hk0 : 0 < 2 := by norm_num
  have hk1 : 1 < 2 := by norm_num
  have hv0 : testC ⟨0, hk0⟩ = 1 := rfl
  have hv1 : testC ⟨1, hk1⟩ = 1 := rfl
  have hp1 : «prefix» testC 1 = 1 := by
    show «prefix» testC (0 + 1) = 1
    rw [prefix_succ testC hk0, prefix_zero, hv0, zero_add]
  have hp2 : «prefix» testC 2 = 2 := by
    show «prefix» testC (1 + 1) = 2
    rw [prefix_succ testC hk1, hp1, hv1]
    norm_num
  have h : ∑ r, testC r = «prefix» testC 2 := (prefix_total testC).symm
  rw [h, hp2]
  norm_num

/-- Every entry of `testCp` is nonnegative. -/
theorem testCp_nonneg : ∀ r : Fin 2, 0 ≤ testCp r := by
  intro r
  fin_cases r
  · show (0 : ℝ) ≤ 3 / 2; norm_num
  · show (0 : ℝ) ≤ 1 / 2; norm_num

/-- Relative perturbation bound for `testCp` vs `testC`. -/
theorem testCp_rel : ∀ r : Fin 2,
    |testCp r - testC r| ≤ (1 / 2 : ℝ) * testC r := by
  intro r
  fin_cases r
  · show |(3 / 2 : ℝ) - 1| ≤ (1 / 2 : ℝ) * 1
    norm_num
  · show |(1 / 2 : ℝ) - 1| ≤ (1 / 2 : ℝ) * 1
    norm_num

/-- Headline bound for `testC` vs `testCp` with `η = 1 / 2`. -/
theorem tvDist_testC_perturbed :
    MathlibExt.Probability.MarkovMixing.tvDist
      (gridLaw (b := 1) testCp testCp_nonneg)
      (fun j => testC j / (∑ r, testC r)) ≤ 2 / 2 + 1 / 2 := by
  have h := tvDist_gridLaw_approx_le (b := 1) testC testCp (1 / 2)
    testC_nonneg testC_pos (by norm_num) (by norm_num) testCp_rel
  simpa using h

/-- The grid law on `testB` with `b = 0` is `![0, 1]`. -/
theorem gridLaw_testB_b0 :
    gridLaw (b := 0) testB testB_nonneg = ![0, 1] := by
  have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by norm_num⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Fin.ext
    have hi : i.val < 1 := i.isLt
    omega
  have hsel : select testB testB_nonneg (⟨0, by norm_num⟩ : Fin (2 ^ 0))
      = 1 := select_b0
  have hsel0 : select testB testB_nonneg (0 : Fin (2 ^ 0)) = 1 := hsel
  funext j
  fin_cases j
  · simp only [gridLaw_eq_card_div testB testB_nonneg _, huniv]
    simp [Finset.filter_singleton, hsel0]
  · simp only [gridLaw_eq_card_div testB testB_nonneg _, huniv]
    simp [Finset.filter_singleton, hsel0]

/-- Exact total variation for `testB` with `b = 0` is `1 / 3`. -/
theorem tvDist_testB_b0_exact :
    MathlibExt.Probability.MarkovMixing.tvDist
      (gridLaw (b := 0) testB testB_nonneg)
      (fun j => testB j / (∑ r, testB r)) = 1 / 3 := by
  have hsum : ∑ r, testB r = 3 := by
    have h := (prefix_total testB).symm
    rw [testB_prefix_two] at h
    exact h
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two,
    gridLaw_testB_b0]
  have hnorm : (fun j : Fin 2 => testB j / (∑ r, testB r))
      = ![1 / 3, 2 / 3] := by
    funext j
    fin_cases j
    · show testB 0 / (∑ r, testB r) = (1 / 3 : ℝ)
      rw [hsum]
      show (1 : ℝ) / 3 = 1 / 3
      norm_num
    · show testB 1 / (∑ r, testB r) = (2 / 3 : ℝ)
      rw [hsum]
      show (2 : ℝ) / 3 = 2 / 3
      norm_num
  have hp : ∀ y, testB y / (∑ r, testB r) = ![1 / 3, 2 / 3] y :=
    fun y => congrFun hnorm y
  simp only [hp]
  rw [Fin.sum_univ_two]
  show (|(0 : ℝ) - 1 / 3| + |(1 : ℝ) - 2 / 3|) / 2 = 1 / 3
  norm_num

/-- Floor count identity: at `b = 0`, no grid point selects index `0` of `testB`. -/
theorem card_select_testB_b0_zero :
    (Finset.univ.filter
      (fun i : Fin (2 ^ 0) => select testB testB_nonneg i = 0)).card = 0 := by
  have hsum : ∑ r, testB r = 3 := by
    have h := (prefix_total testB).symm
    rw [testB_prefix_two] at h
    exact h
  rw [card_select_eq_floor_sub testB testB_nonneg 0 testB_pos]
  show ((⌊(2 ^ 0 : ℝ) * («prefix» testB 1 / ∑ r, testB r)⌋ -
      ⌊(2 ^ 0 : ℝ) * («prefix» testB 0 / ∑ r, testB r)⌋).toNat = 0)
  rw [prefix_zero, testB_prefix_one, hsum]
  have e1 : (2 ^ 0 : ℝ) * ((1 : ℝ) / 3) = 1 / 3 := by norm_num
  have e0 : (2 ^ 0 : ℝ) * ((0 : ℝ) / 3) = 0 := by norm_num
  rw [e1, e0]
  have f1 : ⌊(1 / 3 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [f1, Int.floor_zero, sub_zero]
  rfl

/-- Floor count identity: at `b = 0`, the grid point selects index `1` of `testB`. -/
theorem card_select_testB_b0_one :
    (Finset.univ.filter
      (fun i : Fin (2 ^ 0) => select testB testB_nonneg i = 1)).card = 1 := by
  have hsum : ∑ r, testB r = 3 := by
    have h := (prefix_total testB).symm
    rw [testB_prefix_two] at h
    exact h
  rw [card_select_eq_floor_sub testB testB_nonneg 1 testB_pos]
  show ((⌊(2 ^ 0 : ℝ) * («prefix» testB 2 / ∑ r, testB r)⌋ -
      ⌊(2 ^ 0 : ℝ) * («prefix» testB 1 / ∑ r, testB r)⌋).toNat = 1)
  rw [testB_prefix_one, testB_prefix_two, hsum]
  have e2 : (2 ^ 0 : ℝ) * ((3 : ℝ) / 3) = 1 := by norm_num
  have e1 : (2 ^ 0 : ℝ) * ((1 : ℝ) / 3) = 1 / 3 := by norm_num
  rw [e2, e1]
  have f2 : ⌊(1 : ℝ)⌋ = 1 := Int.floor_one
  have f1 : ⌊(1 / 3 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [f2, f1, sub_zero]
  rfl

/-- Total mass of `testC` equals `2`. -/
theorem testC_sum : ∑ r, testC r = 2 := by
  have hk0 : 0 < 2 := by norm_num
  have hk1 : 1 < 2 := by norm_num
  have hv0 : testC ⟨0, hk0⟩ = 1 := rfl
  have hv1 : testC ⟨1, hk1⟩ = 1 := rfl
  have hp1 : «prefix» testC 1 = 1 := by
    show «prefix» testC (0 + 1) = 1
    rw [prefix_succ testC hk0, prefix_zero, hv0, zero_add]
  have hp2 : «prefix» testC 2 = 2 := by
    show «prefix» testC (1 + 1) = 2
    rw [prefix_succ testC hk1, hp1, hv1]
    norm_num
  have h : ∑ r, testC r = «prefix» testC 2 := (prefix_total testC).symm
  rw [h, hp2]

/-- Total mass of `testCp` equals `2`. -/
theorem testCp_sum : ∑ r, testCp r = 2 := by
  have hk0 : 0 < 2 := by norm_num
  have hk1 : 1 < 2 := by norm_num
  have hv0 : testCp ⟨0, hk0⟩ = 3 / 2 := rfl
  have hv1 : testCp ⟨1, hk1⟩ = 1 / 2 := rfl
  have hp1 : «prefix» testCp 1 = 3 / 2 := by
    show «prefix» testCp (0 + 1) = 3 / 2
    rw [prefix_succ testCp hk0, prefix_zero, hv0, zero_add]
  have hp2 : «prefix» testCp 2 = 2 := by
    show «prefix» testCp (1 + 1) = 2
    rw [prefix_succ testCp hk1, hp1, hv1]
    norm_num
  have h : ∑ r, testCp r = «prefix» testCp 2 := (prefix_total testCp).symm
  rw [h, hp2]

/-- Total mass of `testCp` is positive. -/
theorem testCp_pos : 0 < ∑ r, testCp r := by
  rw [testCp_sum]
  norm_num

/-- Exact total variation for `testC` vs `testCp` is `1 / 4`. -/
theorem tvDist_testC_perturb_exact :
    MathlibExt.Probability.MarkovMixing.tvDist
      (fun j => testCp j / (∑ r, testCp r))
      (fun j => testC j / (∑ r, testC r)) = 1 / 4 := by
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  have hnormCp : (fun j : Fin 2 => testCp j / (∑ r, testCp r))
      = ![3 / 4, 1 / 4] := by
    funext j
    fin_cases j
    · show testCp 0 / (∑ r, testCp r) = (3 / 4 : ℝ)
      rw [testCp_sum]
      show (3 / 2 : ℝ) / 2 = 3 / 4
      norm_num
    · show testCp 1 / (∑ r, testCp r) = (1 / 4 : ℝ)
      rw [testCp_sum]
      show (1 / 2 : ℝ) / 2 = 1 / 4
      norm_num
  have hnormC : (fun j : Fin 2 => testC j / (∑ r, testC r))
      = ![1 / 2, 1 / 2] := by
    funext j
    fin_cases j
    · show testC 0 / (∑ r, testC r) = (1 / 2 : ℝ)
      rw [testC_sum]
      show (1 : ℝ) / 2 = 1 / 2
      norm_num
    · show testC 1 / (∑ r, testC r) = (1 / 2 : ℝ)
      rw [testC_sum]
      show (1 : ℝ) / 2 = 1 / 2
      norm_num
  have hpCp : ∀ y, testCp y / (∑ r, testCp r) = ![3 / 4, 1 / 4] y :=
    fun y => congrFun hnormCp y
  have hpC : ∀ y, testC y / (∑ r, testC r) = ![1 / 2, 1 / 2] y :=
    fun y => congrFun hnormC y
  simp only [hpCp, hpC]
  rw [Fin.sum_univ_two]
  show (|(3 / 4 : ℝ) - 1 / 2| + |(1 / 4 : ℝ) - 1 / 2|) / 2 = 1 / 4
  norm_num

/-- Normalized-perturbation bound for `testC` vs `testCp` at `η = 1 / 2`. -/
theorem tvDist_testC_normalized_le :
    MathlibExt.Probability.MarkovMixing.tvDist
      (fun j => testCp j / (∑ r, testCp r))
      (fun j => testC j / (∑ r, testC r)) ≤ 1 / 2 :=
  tvDist_normalized_le testC testCp (1 / 2) testCp_nonneg testC_pos testCp_pos
    testCp_rel

/-- Test vector `![1, 0]` on `Fin 2`. -/
def testD : Fin 2 → ℝ := ![1, 0]

/-- Every entry of `testD` is nonnegative. -/
theorem testD_nonneg : ∀ r : Fin 2, 0 ≤ testD r := by
  intro r
  fin_cases r
  · show (0 : ℝ) ≤ 1; norm_num
  · show (0 : ℝ) ≤ 0; norm_num

/-- Prefix of `testD` at `1` equals `1`. -/
theorem testD_prefix_one : «prefix» testD 1 = 1 := by
  have hk : 0 < 2 := by norm_num
  have hv : testD ⟨0, hk⟩ = 1 := rfl
  show «prefix» testD (0 + 1) = 1
  rw [prefix_succ testD hk, prefix_zero, hv, zero_add]

/-- Prefix of `testD` at `2` equals `1`. -/
theorem testD_prefix_two : «prefix» testD 2 = 1 := by
  have hk : 1 < 2 := by norm_num
  have hv : testD ⟨1, hk⟩ = 0 := rfl
  show «prefix» testD (1 + 1) = 1
  rw [prefix_succ testD hk, testD_prefix_one, hv, add_zero]

/-- Total mass of `testD` is positive. -/
theorem testD_pos : 0 < ∑ r, testD r := by
  have h : ∑ r, testD r = «prefix» testD 2 := (prefix_total testD).symm
  rw [h, testD_prefix_two]
  norm_num

/-- Trailing zero: with `b = 0`, `testD` selects index `0`. -/
theorem select_trailing_zero :
    select testD testD_nonneg (⟨0, by norm_num⟩ : Fin (2 ^ 0)) = 0 := by
  have hsum : ∑ r, testD r = 1 := by
    have h := (prefix_total testD).symm
    rw [testD_prefix_two] at h
    exact h
  rw [select_eq_iff testD testD_nonneg _ 0 testD_pos]
  constructor
  · show «prefix» testD 0
        < gridPoint 0 (⟨0, by norm_num⟩ : Fin (2 ^ 0)) * ∑ r, testD r
    rw [prefix_zero, hsum]
    simp only [gridPoint]
    norm_num
  · show gridPoint 0 (⟨0, by norm_num⟩ : Fin (2 ^ 0)) * ∑ r, testD r
        ≤ «prefix» testD 1
    rw [testD_prefix_one, hsum]
    simp only [gridPoint]
    norm_num

/-- Grid point value at `b = 0`. -/
theorem gridPoint_zero_zero : gridPoint 0 0 = 1 := by norm_num [gridPoint]

/-- Last grid point at `b = 1`. -/
theorem gridPoint_one_one : gridPoint 1 1 = 1 := by norm_num [gridPoint]

#print axioms select_eq_iff

#print axioms card_select_eq_floor_sub

#print axioms sum_gridLaw

#print axioms tvDist_gridLaw_approx_le

#print axioms tvDist_normalized_le

#print axioms tvDist_gridLaw_le

end Cslib.Bioinformatics.CRNGridChoice

end
