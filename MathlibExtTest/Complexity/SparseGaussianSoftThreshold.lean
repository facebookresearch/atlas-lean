/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseGaussianSoftThreshold
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (hs : S.Nonempty)
    (hc : (univ \ S).Nonempty) :
    let H := fun t : ℝ => ∫ z : ℝ, max (|z|-t) 0 ∂gaussianReal 0 1
    ∃ b > (0 : ℝ), ∀ t > b, ((univ \ S).card : ℝ) * H t < (S.card : ℝ) * t := by
  intro H
  obtain ⟨_, b, pb, eq, _, _⟩ := sparse_gaussian_soft_threshold S hs hc
  refine ⟨b, pb, ?_⟩; intro t gt
  have le : H t ≤ H b := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => le_max_right _ _) _
      (Filter.Eventually.of_forall fun z => max_le_max_right _ (sub_le_sub_left gt.le _))
    exact (((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable (by norm_num)).abs.sub
      (integrable_const _)).sup (integrable_const 0)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
  rw [←eq]; exact mul_lt_mul_of_pos_left gt (Nat.cast_pos.mpr (card_pos.mpr hs))
