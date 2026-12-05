/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.BranchingProcess.ThreeStateBroadcast
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression tests for the three-state broadcast law -/

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory.ThreeStateBroadcast

private lemma negHalf_admissible : Admissible (-(1 / 2 : ℝ)) := by
  rw [admissible_iff]
  norm_num

private lemma zero_admissible : Admissible (0 : ℝ) := by
  rw [admissible_iff]
  norm_num

local notation "reveal" => observationLaw 0 zero_admissible (PMF.pure 2) 0

-- The public equation works without unfolding the observation law on import.
example (i : Spin) : reveal i = PMF.pure (Observation.leaf i) := by
  fail_if_success rfl
  exact observationLaw_zero ..

private lemma marginal_reveal (j : Spin) :
    marginal reveal (Observation.leaf j) = uniformSpin j := by
  rw [marginal_apply, Finset.sum_eq_single j]
  · simp [PMF.pure_apply]
  · intro i _ hi
    simp [PMF.pure_apply, Ne.symm hi]
  · simp

private lemma posterior_reveal (j : Spin) : posterior reveal (Observation.leaf j) = PMF.pure j := by
  have h0 : uniformSpin j ≠ 0 := by simp [uniformSpin_apply]
  have htop := uniformSpin.apply_ne_top j
  ext i
  rw [posterior_apply_of_marginal_ne_zero _ (by rwa [marginal_reveal]), marginal_reveal,
    joint_apply]
  by_cases h : i = j
  · subst i
    simp only [observationLaw_zero, PMF.pure_apply, ite_true, mul_one]
    exact ENNReal.div_self h0 htop
  · simp [PMF.pure_apply, h, Ne.symm h]

-- Even if the channel loses all information at later depths, depth zero reveals the root.
example : advantage 0 zero_admissible (PMF.pure 2) 0 = (2 / 3 : ℝ) := by
  fail_if_success rfl
  rw [advantage_eq_expectedTV, expectedTV_eq_tsum, ← Observation.leaf.tsum_eq]
  rw [tsum_fintype]
  simp only [tvContribution_eq, marginal_reveal, posterior_reveal, uniformSpin_apply,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 3 : ℝ)), PMF.pure_apply, Fin.sum_univ_three]
  norm_num

local notation "K" => channel (-(1 / 2 : ℝ)) negHalf_admissible (0 : Spin)
private abbrev fixed (b : ℕ) :=
  observationLaw (-(1 / 2 : ℝ)) negHalf_admissible (PMF.pure b)

private lemma negative_row (i : Spin) :
    K i = if (0 : Spin) = i then 0 else ENNReal.ofReal (1 / 2) := by
  rw [channel_apply, channelWeight_eq]
  split_ifs <;> norm_num

private lemma childLaw (b : ℕ) : (K).bind (fixed b 0) = (K).map Observation.leaf := by
  rw [← PMF.bind_pure_comp]
  congr 1
  funext i
  exact observationLaw_zero ..

open scoped Classical in
private lemma oneChild_apply (m : Multiset (Observation 0)) (hm : m.card = 1) :
    fixed 1 1 0 (Observation.node 0 m) =
      ∑ a : Spin, if m = Observation.leaf a ::ₘ 0 then K a else 0 := by
  classical
  rw [observationLaw_node_apply, hm, childLaw, iidMultiset_succ _ 0, iidMultiset_zero]
  simp only [PMF.pure_apply, ite_true, one_mul, PMF.pure_map, PMF.bind_map, Function.comp_apply,
    PMF.bind_apply, tsum_fintype, mul_ite, mul_one, mul_zero]

open scoped Classical in
private lemma twoChildren_apply (m : Multiset (Observation 0)) (hm : m.card = 2) :
    fixed 2 1 0 (Observation.node 0 m) = ∑ a : Spin, ∑ b : Spin,
      if m = Observation.leaf a ::ₘ Observation.leaf b ::ₘ 0 then K a * K b else 0 := by
  classical
  rw [observationLaw_node_apply, hm, childLaw, iidMultiset_succ _ 1, iidMultiset_succ _ 0,
    iidMultiset_zero]
  simp only [PMF.pure_apply, ite_true, one_mul, PMF.map_bind, PMF.pure_map, PMF.bind_map,
    Function.comp_apply, PMF.bind_apply, tsum_fintype, Finset.mul_sum, mul_ite, mul_one, mul_zero]

private lemma leaf_pair_eq_iff (a b c d : Spin) :
    (Observation.leaf a ::ₘ Observation.leaf b ::ₘ 0 =
      Observation.leaf c ::ₘ Observation.leaf d ::ₘ 0) ↔
      (a ::ₘ b ::ₘ (0 : Multiset Spin) = c ::ₘ d ::ₘ 0) := by
  constructor
  · intro h
    simpa using congrArg (Multiset.map Observation.leaf.symm) h
  · intro h
    simpa using congrArg (Multiset.map Observation.leaf) h

private lemma mixed (a b : Spin) :
    Observation.leaf 1 ::ₘ Observation.leaf 2 ::ₘ 0 =
      Observation.leaf a ::ₘ Observation.leaf b ::ₘ 0 ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  rw [leaf_pair_eq_iff]
  fin_cases a <;> fin_cases b <;> decide

private lemma repeated (a b : Spin) :
    Observation.leaf 1 ::ₘ Observation.leaf 1 ::ₘ 0 =
      Observation.leaf a ::ₘ Observation.leaf b ::ₘ 0 ↔ a = 1 ∧ b = 1 := by
  rw [leaf_pair_eq_iff]
  fin_cases a <;> fin_cases b <;> decide

private lemma half_mul_half : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) =
    ENNReal.ofReal (1 / 4) := by
  rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  norm_num

-- At the negative endpoint, one child is never the parent spin and each other spin has mass 1/2.
example : fixed 1 1 0 (Observation.node 0 (Observation.leaf 1 ::ₘ 0)) = ENNReal.ofReal (1 / 2) := by
  rw [oneChild_apply _ (by simp)]
  calc
    _ = K 1 := by simp
    _ = _ := by rw [negative_row, ite_eq_right (by decide)]

-- Two different children have mass 1/2, not zero as under reusing a single draw.
example : fixed 2 1 0 (Observation.node 0 (Observation.leaf 1 ::ₘ Observation.leaf 2 ::ₘ 0)) =
    ENNReal.ofReal (1 / 2) := by
  rw [twoChildren_apply _ (by simp)]
  simp only [mixed]
  calc
    _ = K 1 * K 2 + K 2 * K 1 := by simp [Fin.sum_univ_three]
    _ = _ := by
      simp only [negative_row, ite_eq_right (show (0 : Spin) ≠ 1 by decide),
        ite_eq_right (show (0 : Spin) ≠ 2 by decide), half_mul_half]
      rw [← ENNReal.ofReal_add (by norm_num : 0 ≤ (1 / 4 : ℝ))
        (by norm_num : 0 ≤ (1 / 4 : ℝ))]
      norm_num

-- Both copies are retained, and their mass is not doubled by permuting identical observations.
example : fixed 2 1 0 (Observation.node 0 (Observation.leaf 1 ::ₘ Observation.leaf 1 ::ₘ 0)) =
    ENNReal.ofReal (1 / 4) := by
  rw [twoChildren_apply _ (by simp)]
  simp only [repeated]
  calc
    _ = K 1 * K 1 := by simp [Fin.sum_univ_three]
    _ = _ := by
      simp only [negative_row, ite_eq_right (show (0 : Spin) ≠ 1 by decide), half_mul_half]

-- At positive depth, zero correlation makes every conditional observation law the same.
example (offspring : PMF ℕ) (h : ℕ) : advantage 0 zero_admissible offspring (h + 1) = 0 := by
  rw [advantage_eq_expectedTV]
  have hconst : observationLaw 0 zero_admissible offspring (h + 1) =
      fun _ ↦ observationLaw 0 zero_admissible offspring (h + 1) 0 := by
    funext i
    exact observationLaw_zeroCorrelation zero_admissible offspring h i 0
  rw [hconst, expectedTV_const]

example (i : Spin) : observationLaw 0 zero_admissible (poissonOffspring 0) 1 i =
    PMF.pure (Observation.node 0 0) := by
  rw [poissonOffspring_zero, observationLaw_no_offspring]

-- A nonempty observation has zero weight at fixed branching zero, even in the TV sum.
example : tvContribution (fixed 0 1) (Observation.node 0 (Observation.leaf 1 ::ₘ 0)) = 0 := by
  apply tvContribution_of_marginal_eq_zero
  rw [marginal_apply]
  simp [observationLaw_no_offspring, PMF.pure_apply]
