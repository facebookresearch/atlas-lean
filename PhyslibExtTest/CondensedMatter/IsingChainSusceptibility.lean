/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.IsingChainSusceptibility
import Mathlib.Tactic.NormNum

/-! Diagnostics for the Ising-chain magnetic response and correlation sum. -/

open Filter Topology StatMech.IsingChain
open WantedExt.Analysis.IsingChainTransferMatrixWanted

-- The actual response of uncoupled spins at inverse temperature three.
example : HasDerivAt (magnetization 0 3) 3 0 := by
  simpa using hasDerivAt_magnetization_zero 0 3

-- Positive and negative couplings distinguish aligned and alternating correlations.
private lemma exp_log_two : Real.exp (2 * (1 : ℝ) * (Real.log 2 / 2)) = 2 := by
  have harg : 2 * (1 : ℝ) * (Real.log 2 / 2) = Real.log 2 := by ring
  rw [harg, Real.exp_log (by norm_num)]

private lemma coupling_log_two : reducedCoupling (Real.log 2 / 2) 1 = (1 / 3 : ℝ) := by
  have h := reducedCoupling_response (Real.log 2 / 2) 1
  rw [exp_log_two] at h
  have ht : reducedCoupling (Real.log 2 / 2) 1 < 1 :=
    lt_of_le_of_lt (le_abs_self _) (Real.abs_tanh_lt_one _)
  have hn := sub_ne_zero.mpr (ne_of_gt ht)
  have hc := (div_eq_iff hn).mp h
  linarith

example : ringCorrelationSusceptibility 2 (Real.log 2 / 2) 1 = (8 / 5 : ℝ) := by
  rw [ringCorrelationSusceptibility_eq _ _ _ (by norm_num), exp_log_two, coupling_log_two]
  norm_num

example : ringCorrelationSusceptibility 2 (-(Real.log 2 / 2)) 1 = (2 / 5 : ℝ) := by
  have ht : reducedCoupling (-(Real.log 2 / 2)) 1 = (-1 / 3 : ℝ) := by
    simp only [reducedCoupling, one_mul, Real.tanh_neg]
    change -reducedCoupling (Real.log 2 / 2) 1 = _
    rw [coupling_log_two]
    norm_num
  have he : Real.exp (2 * (1 : ℝ) * (-(Real.log 2 / 2))) = (1 / 2 : ℝ) := by
    have harg : 2 * (1 : ℝ) * (-(Real.log 2 / 2)) = -(2 * (1 : ℝ) * (Real.log 2 / 2)) := by ring
    rw [harg, Real.exp_neg, exp_log_two]
    norm_num
  rw [ringCorrelationSusceptibility_eq _ _ _ (by norm_num), he, ht]
  norm_num

-- A one-site ring retains its self-bond, with susceptibility independent of that bond.
example : ringCorrelationSusceptibility 1 (Real.log 2 / 2) 1 = 1 := by
  rw [ringCorrelationSusceptibility_eq _ _ _ (by norm_num), exp_log_two, coupling_log_two]
  norm_num

example : Tendsto (fun n : ℕ => ringCorrelationSusceptibility (n + 1) (Real.log 2 / 2) 1)
    atTop (𝓝 2) := by
  have h := ringCorrelationSusceptibility_limit (Real.log 2 / 2) 1 (by norm_num)
  simpa only [zeroFieldSusceptibility_eq, exp_log_two, one_mul] using h

#print axioms hasDerivAt_magnetization_zero
#print axioms zeroFieldSusceptibility_eq
#print axioms reducedCoupling_response
#print axioms hasSum_positive_correlations
#print axioms infiniteCorrelationSusceptibility_eq
#print axioms ringCorrelationSusceptibility_eq
#print axioms ringCorrelationSusceptibility_limit
