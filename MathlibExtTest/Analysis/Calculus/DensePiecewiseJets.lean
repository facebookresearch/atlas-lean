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

open Set Filter
open scoped Topology

noncomputable section

private def Q : Set ℝ := range ((↑) : ℚ → ℝ)
local instance : DecidablePred (· ∈ Q) := Classical.decPred _
private lemma hQ : Dense Q := Rat.denseRange_cast
private lemma hQc : Dense Qᶜ := dense_irrational

-- At a continuity point the rational limit f(x) and the irrational limit zero agree.
private lemma rational_branch_zero {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x)
    (h : ContinuousAt (Q.piecewise f (fun _ => 0)) x) : f x = 0 := by
  have : (𝓝[Q] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hQ x)
  have : (𝓝[Qᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hQc x)
  have h₁ := (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Q.piecewise_eqOn f (fun _ => 0)).symm.eventuallyEq_nhdsWithin
  have h₂ := (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[Qᶜ] x)).congr'
    (Q.piecewise_eqOn_compl f (fun _ => 0)).symm.eventuallyEq_nhdsWithin
  exact (tendsto_nhds_unique h₁ h.continuousWithinAt).trans
    (tendsto_nhds_unique h.continuousWithinAt h₂)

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
    exact hx (by simpa using rational_branch_zero hc.continuousAt h)

-- Agreement of branch values alone is enough for continuity, but not differentiability.
example : let F := Q.piecewise id (fun _ : ℝ => (0 : ℝ))
    ContinuousAt F 0 ∧ ¬ DifferentiableAt ℝ F 0 := by
  classical
  dsimp only
  have hval : Q.piecewise id (fun _ : ℝ => (0 : ℝ)) 0 = 0 := by
    by_cases h : (0 : ℝ) ∈ Q <;> simp [piecewise, h]
  have h₁ := continuousAt_id.continuousWithinAt.congr (Q.piecewise_eqOn id (fun _ => 0)) hval
  have h₂ := continuousAt_const.continuousWithinAt.congr (Q.piecewise_eqOn_compl id _) hval
  refine ⟨by simpa only [union_compl_self, continuousWithinAt_univ] using h₁.union h₂, ?_⟩
  intro h
  obtain ⟨_, h₁, h₂⟩ := (hasFDerivAt_piecewise_dense_iff hQ hQc continuous_id continuous_const).mp
    h.hasFDerivAt
  have he := (hasDerivAt_id (0 : ℝ)).unique h₁.hasDerivAt
  have hz := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique h₂.hasDerivAt
  exact one_ne_zero (he.trans hz.symm)

-- Even two smooth branches with identical slopes need not glue continuously if their values differ.
example (x : ℝ) : ¬ ContinuousAt (Q.piecewise (fun _ => (1 : ℝ)) (fun _ => 0)) x := by
  classical
  exact fun h => one_ne_zero (rational_branch_zero continuousAt_const h)
