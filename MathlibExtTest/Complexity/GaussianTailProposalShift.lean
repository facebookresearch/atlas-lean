/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianTailProposalShift
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real ProbabilityTheory MeasureTheory Set

example (t : ℝ) :
    ∃ b > (0 : ℝ), exp (b ^ 2) * cdf (gaussianReal 0 1) (-t - b) < cdf (gaussianReal 0 1) (-t) := by
  obtain ⟨_, rep, b, pos, _, _, gap, _⟩ := gaussian_tail_proposal_shift t
  refine ⟨b, pos, ?_⟩; have h := gap 0; rw [rep, rep] at h
  simp only [zero_pow (by decide : 2 ≠ 0), exp_zero, one_mul, sub_zero, zero_sub, neg_sq] at h
  have positive x : 0 < cdf (gaussianReal 0 1) x :=
    (cdf_nonneg _ (x - 1)).trans_lt (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))
  apply (log_lt_log_iff (mul_pos (exp_pos _) (positive _)) (positive _)).mp
  nlinarith only [h, sq_pos_of_pos pos]
