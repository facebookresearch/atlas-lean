/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WeightedNormalBand

open MeasureTheory ProbabilityTheory Filter Topology

-- The contrast direction need not converge: alternate between two different cohorts.
example (z : ℝ) :
    let w := fun k (i : Fin 2) ↦ if i.val = k % 2 then (1 : ℝ) else 0
    Tendsto (fun k ↦ (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).real
      {ω | |∑ i, w k i * ω i| ≤ z * Real.sqrt (∑ i, w k i ^ 2 * 1)}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  dsimp only
  apply tendsto_weighted_normal_band (fun _ : Fin 2 ↦ gaussianReal 0 1)
    (fun _ _ x ↦ (x, (1 : ℝ)))
  · intro k
    rw [Fin.sum_univ_two]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> norm_num [h]
  · intro i
    exact tendstoInDistribution_const (by fun_prop)
