/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.DensePiecewiseJets
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic.NormNum

open Set

noncomputable section

private def Q : Set ℝ := range ((↑) : ℚ → ℝ)
local instance : DecidablePred (· ∈ Q) := Classical.decPred _
private lemma hQ : Dense Q := Rat.denseRange_cast
private lemma hQc : Dense Qᶜ := dense_irrational

-- Lebl's example: genuine derivative zero at the origin and discontinuity at every other point.
example : let F := Q.piecewise (fun x : ℝ => x ^ 2) (fun _ => 0)
    HasDerivAt F 0 0 ∧ ∀ x ≠ 0, ¬ ContinuousAt F x := by
  classical
  dsimp only
  have hc : Continuous (fun x : ℝ => x ^ 2) := continuous_pow 2
  constructor
  · have hs : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    apply hasDerivAt_iff_hasFDerivAt.mpr
    exact (hasFDerivAt_piecewise_dense_iff hQ hQc hc continuous_const).mpr
      ⟨by norm_num, hs.hasFDerivAt, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt⟩
  · intro x hx h
    have he := (continuousAt_piecewise_dense_iff hQ hQc hc.continuousAt continuousAt_const).mp h
    exact hx (by simpa using he)

-- Agreement of branch values alone is enough for continuity, but not differentiability.
example : let F := Q.piecewise id (fun _ : ℝ => (0 : ℝ))
    ContinuousAt F 0 ∧ ¬ DifferentiableAt ℝ F 0 := by
  classical
  dsimp only
  refine ⟨(continuousAt_piecewise_dense_iff hQ hQc continuousAt_id continuousAt_const).mpr rfl, ?_⟩
  intro h
  obtain ⟨_, h₁, h₂⟩ := (hasFDerivAt_piecewise_dense_iff hQ hQc continuous_id continuous_const).mp
    h.hasFDerivAt
  have he := (hasDerivAt_id (0 : ℝ)).unique h₁.hasDerivAt
  have hz := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique h₂.hasDerivAt
  exact one_ne_zero (he.trans hz.symm)

-- Even two smooth branches with identical slopes need not glue continuously if their values differ.
example (x : ℝ) : ¬ ContinuousAt (Q.piecewise (fun _ => (1 : ℝ)) (fun _ => 0)) x := by
  classical
  exact fun h => one_ne_zero ((continuousAt_piecewise_dense_iff hQ hQc
    continuousAt_const continuousAt_const).mp h)
