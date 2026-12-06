/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood

/-!
# Tests for the maximum likelihood rearrangement distance on a rearrangement group
-/

namespace DomainsTest.Biology.ComputationalBiology.RearrangementWalkLikelihoodTest

open Equiv Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood
open scoped NNReal Pointwise

/-! The adjacent-pair inversions of a circular genome: nine for nine regions, `(12)`, `(23)` and
`(31)` for three, and the single transposition for two regions. -/

example : (circularSwaps 9).card = 9 := by decide
example : swap (8 : ZMod 9) 0 ∈ circularSwaps 9 := by decide
example : swap (1 : ZMod 9) 3 ∉ circularSwaps 9 := by decide
example : circularSwaps 3 = {swap 1 2, swap 2 3, swap 3 1} := by decide
example : (circularSwaps 2).card = 1 := by decide

/-! Rotations and reflections are in the dihedral group of the circle and normalise the
adjacent-pair inversions; a transposition of two adjacent positions is not in it for nine
regions. -/

example : Equiv.addRight (1 : ZMod 9) ∈ dihedralSubgroup 9 := ⟨.r 1, rfl⟩
example : dihedralPerm 9 (.sr 0) 2 = -2 := rfl
example : dihedralPerm 9 (.sr 2) 0 = -2 := rfl
example : dihedralPerm 9 (.sr 0) * swap 1 2 * (dihedralPerm 9 (.sr 0))⁻¹ ∈ circularSwaps 9 :=
  (dihedralSubgroup_le_normalizer 9 ⟨.sr 0, rfl⟩ (swap 1 2)).1 (by decide)

/-! `D_9` has the 18 rotations and reflections of nine positions; for three regions they are all
six permutations. -/

example : Nat.card (dihedralSubgroup 9) = 18 := card_dihedralSubgroup 9 (by norm_num)

private theorem rwl_dihedralSubgroup_three_eq_top : dihedralSubgroup 3 = ⊤ := by
  refine Subgroup.eq_top_of_card_eq _ ?_
  rw [card_dihedralSubgroup 3 le_rfl, Nat.card_perm, Nat.card_zmod]
  rfl

/-! Walk counts: one empty walk to the identity and none elsewhere; each generator is reached by
one walk of length one; with three regions, `α_2(e) = 3` (a generator and back) and the
transpositions are reached by no walk of even length. -/

example : walkCount (circularSwaps 9) 0 (1 : Perm (ZMod 9)) = 1 := by
  rw [walkCount_zero]
  rfl

example : walkCount (circularSwaps 9) 0 (swap 1 2) = 0 := by
  rw [walkCount_zero]
  decide

example : walkCount (circularSwaps 9) 1 (swap 1 2) = 1 := by
  rw [walkCount_succ]
  simp only [walkCount_zero]
  decide

example : walkCount (circularSwaps 3) 2 (1 : Perm (ZMod 3)) = 3 := by
  simp only [walkCount_succ, walkCount_zero]
  decide

example : walkCount (circularSwaps 3) 2 (swap 1 2) = 0 := by
  simp only [walkCount_succ, walkCount_zero]
  decide

/-! The likelihoods of the six arrangements of three regions sum to one. -/

example (μ : ℝ≥0) : ∑ g : Perm (ZMod 3), likelihood (circularSwaps 3) g μ = 1 :=
  sum_likelihood _ (by decide) μ

/-! With no generators only the empty walk remains, so with `x / 0 = 0` the likelihood is
`e^{-μ}` at the identity and `0` elsewhere. -/

private theorem rwl_likelihood_no_generators (g : Perm (ZMod 3)) (μ : ℝ≥0) :
    likelihood (∅ : Finset (Perm (ZMod 3))) g μ = if g = 1 then Real.exp (-(μ : ℝ)) else 0 := by
  rw [← (hasSum_likelihood _ g μ).tsum_eq, tsum_eq_single 0]
  · rw [walkCount_zero]
    split_ifs <;> simp
  · intro i hi
    have h0 : walkCount (∅ : Finset (Perm (ZMod 3))) i g = 0 := by
      simpa [zero_pow hi] using walkCount_le (∅ : Finset (Perm (ZMod 3))) i g
    simp [h0]

/-! The likelihood of reaching a set of arrangements: from the identity, the whole group is
reached with weight `1` and a single arrangement with its likelihood; for three regions every
coset of `D_3`, which is all of `S_3`, is reached with weight `1`. -/

private theorem rwl_setLikelihood_univ (μ : ℝ≥0) :
    setLikelihood (circularSwaps 3) 1 Set.univ μ = 1 := by
  have h : ∀ i : ℕ, (Nat.card {w : Fin i → circularSwaps 3 // 1 * wordProd w ∈ Set.univ} : ℝ) /
      ((circularSwaps 3).card : ℝ) ^ i = 1 := by
    intro i
    have hS : ((circularSwaps 3).card : ℝ) ≠ 0 := by
      exact_mod_cast (show (circularSwaps 3).card ≠ 0 by decide)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun w => Set.mem_univ _), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow,
      div_self (pow_ne_zero _ hS)]
  simp only [setLikelihood, h, mul_one]
  exact (ProbabilityTheory.hasSum_one_poissonMeasure μ).tsum_eq

private theorem rwl_setLikelihood_singleton (g : Perm (ZMod 3)) (μ : ℝ≥0) :
    setLikelihood (circularSwaps 3) 1 {g} μ = likelihood (circularSwaps 3) g μ := by
  simp only [setLikelihood, likelihood, walkCount, one_mul, Set.mem_singleton_iff]

example (μ : ℝ≥0) :
    setLikelihood (circularSwaps 3) 1 {swap 1 2} μ = Real.exp (-(μ : ℝ)) / 3 * Real.sinh μ := by
  rw [rwl_setLikelihood_singleton]
  exact ((maximum_likelihood_rearrangement_distance (circularSwaps (3 : ℕ))).2.2.2.2.2.2.2.1.2
    μ).2.1

example (g : Perm (ZMod 3)) (μ : ℝ≥0) :
    setLikelihood (circularSwaps 3) 1 (g • (dihedralSubgroup 3 : Set (Perm (ZMod 3)))) μ = 1 := by
  rw [rwl_dihedralSubgroup_three_eq_top, Subgroup.coe_top, Set.smul_set_univ,
    rwl_setLikelihood_univ]

/-! At `μ = 0` no event occurs: the likelihood is `1` at the identity and `0` elsewhere. -/

example (g : Perm (ZMod 9)) :
    likelihood (circularSwaps 9) g 0 = if g = 1 then 1 else 0 := by
  rw [← (hasSum_likelihood (circularSwaps 9) g 0).tsum_eq, tsum_eq_single 0]
  · simp [walkCount_zero]
  · intro i hi
    simp [hi]

/-! Minimal distances: `0` for the identity and `1` for a generator. -/

example : minDistance (circularSwaps 9) (1 : Perm (ZMod 9)) = 0 :=
  minDistance_eq (by rw [walkCount_zero]; decide) fun i hi => absurd hi (Nat.not_lt_zero i)

example : minDistance (circularSwaps 9) (swap 1 2) = 1 := by
  refine minDistance_eq ?_ fun i hi => ?_
  · rw [walkCount_succ]
    simp only [walkCount_zero]
    decide
  · rw [Nat.lt_one_iff.1 hi, walkCount_zero]
    decide

/-! Maximum likelihood estimates for three regions: the likelihood `(1 - e^{-2μ})/6` of `(12)`
increases towards `1/6` without reaching it, so `(12)` has no estimate, while the likelihood
`(2 e^{-μ} + (1 + e^{-2μ})/2)/3` of the identity decreases from `1`, so its one estimate is `0`. -/

private theorem likelihood_three_swap_eq (μ : ℝ≥0) :
    likelihood (circularSwaps 3) (swap 1 2) μ = (1 - Real.exp (-2 * μ)) / 6 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨-, h3⟩, -⟩ :=
    maximum_likelihood_rearrangement_distance (circularSwaps (3 : ℕ))
  rw [(h3 μ).2.1, Real.sinh_eq]
  have h1 : Real.exp (-(μ : ℝ)) * Real.exp μ = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(μ : ℝ)) * Real.exp (-(μ : ℝ)) = Real.exp (-2 * μ) := by
    rw [← Real.exp_add]
    ring_nf
  linear_combination (h1 - h2) / 6

private theorem likelihood_three_one_eq (μ : ℝ≥0) :
    likelihood (circularSwaps 3) 1 μ =
      (2 * Real.exp (-(μ : ℝ)) + (1 + Real.exp (-2 * μ)) / 2) / 3 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨-, h3⟩, -⟩ :=
    maximum_likelihood_rearrangement_distance (circularSwaps (3 : ℕ))
  rw [(h3 μ).1, Real.cosh_eq]
  have h1 : Real.exp (-(μ : ℝ)) * Real.exp μ = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(μ : ℝ)) * Real.exp (-(μ : ℝ)) = Real.exp (-2 * μ) := by
    rw [← Real.exp_add]
    ring_nf
  linear_combination (h1 + h2) / 6

example : mleSet (circularSwaps 3) (swap 1 2) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun μ hμ => ?_
  have h := isMaxOn_iff.1 hμ (μ + 1) (Set.mem_univ _)
  rw [likelihood_three_swap_eq, likelihood_three_swap_eq] at h
  have : Real.exp (-2 * ((μ + 1 : ℝ≥0) : ℝ)) < Real.exp (-2 * (μ : ℝ)) :=
    Real.exp_lt_exp.2 (by push_cast; linarith)
  linarith

example : mleSet (circularSwaps 3) 1 = {0} := by
  have hlt : ∀ μ : ℝ≥0, 0 < μ → likelihood (circularSwaps 3) 1 μ < 1 := by
    intro μ hμ
    rw [likelihood_three_one_eq]
    have hμ' : (0 : ℝ) < μ := hμ
    have h1 : Real.exp (-(μ : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 : Real.exp (-2 * (μ : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h0 : likelihood (circularSwaps 3) 1 0 = 1 := by
    rw [likelihood_three_one_eq]
    norm_num
  ext μ
  change IsMaxOn (likelihood (circularSwaps 3) 1) Set.univ μ ↔ μ = 0
  constructor
  · intro hμ
    by_contra hne
    have := isMaxOn_iff.1 hμ 0 (Set.mem_univ _)
    linarith [hlt μ (pos_iff_ne_zero.2 hne)]
  · rintro rfl
    refine isMaxOn_iff.2 fun ν _ => ?_
    rw [h0]
    rcases eq_or_ne ν 0 with rfl | hν
    · rw [h0]
    · exact (hlt ν (pos_iff_ne_zero.2 hν)).le

end DomainsTest.Biology.ComputationalBiology.RearrangementWalkLikelihoodTest
