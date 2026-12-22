/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.PointEvaluationNorms
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The supremum metric, finite sums and moving evaluations on a compact interval -/

open Set Filter Topology ContinuousMap

namespace PointEvaluationNormsTest

-- Lebl I v6.3, §7.5, Exercise 7.5.11(a,b), p. 294: Mathlib's metric on the function space
-- has the prescribed distance, and evaluation at each fixed point is continuous.
example {X : Type*} [MetricSpace X] [CompactSpace X] :
    ∃ d : MetricSpace C(X, ℝ), letI := d
      (∀ f g : C(X, ℝ), dist f g = ⨆ x : X, |f x - g x|) ∧
        ∀ x : X, Continuous (fun f : C(X, ℝ) ↦ f x) := by
  refine ⟨inferInstance, fun f g ↦ ?_, fun x ↦ (evalCLM ℝ (M := ℝ) x).continuous⟩
  simpa only [Real.dist_eq] using (ContinuousMap.dist_eq_iSup (f := f) (g := g))

-- Mixed signs cannot cancel at distinct points; zero coefficients cause no difficulty.
example : let a (i : Fin 3) : ℝ := if i = 0 then -3 else if i = 1 then 0 else 2
          ‖∑ i, a i • (evalCLM ℝ i : C(Fin 3, ℝ) →L[ℝ] ℝ)‖ = 5 := by
  dsimp only
  rw [norm_sum_smul_evalCLM]
  norm_num [Fin.sum_univ_three]

-- The support must count a repeated point only once, with its two coefficients combined.
example {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] (x : X) :
    ‖(3 : ℝ) • (evalCLM ℝ x : C(X, ℝ) →L[ℝ] ℝ) + (-2 : ℝ) • evalCLM ℝ x‖ = 1 := by
  rw [← add_smul, show (3 : ℝ) + -2 = 1 by norm_num, one_smul]
  simpa using norm_sum_smul_evalCLM ({x} : Finset X) (fun _ ↦ (1 : ℝ))

-- A concrete contrast: at points 1/(n+1) in the unit interval, all individual function
-- values converge to their value at zero, yet the functionals never get closer than two.
example : ∃ u : ℕ → unitInterval,
    (∀ f : C(unitInterval, ℝ), Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f 0))) ∧
    (∀ n, dist (evalCLM ℝ (u n) : C(unitInterval, ℝ) →L[ℝ] ℝ) (evalCLM ℝ 0) = 2) ∧
    ¬ Tendsto (fun n ↦ (evalCLM ℝ (u n) : C(unitInterval, ℝ) →L[ℝ] ℝ)) atTop (𝓝 (evalCLM ℝ 0)) := by
  let u (n : ℕ) : unitInterval := ⟨1 / ((n : ℝ) + 1), by
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩⟩
  have hu : Tendsto u atTop (𝓝 0) := tendsto_subtype_rng.mpr
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hn (n : ℕ) : u n ≠ 0 := fun he ↦ (show 0 < (u n : ℝ) by dsimp [u]; positivity).ne'
    (congrArg Subtype.val he)
  refine ⟨u, fun f ↦ (f.continuous.tendsto 0).comp hu, fun n ↦ dist_evalCLM_of_ne (hn n), ?_⟩
  intro h
  obtain ⟨n, he⟩ := ((tendsto_evalCLM_iff_eventuallyEq u 0).1 h).exists
  exact hn n he

-- The converse filter implication: changing finitely many terms cannot affect norm convergence.
example {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] (x y : X) :
    Tendsto (fun n : ℕ ↦ (evalCLM ℝ (if n = 0 then y else x) : C(X, ℝ) →L[ℝ] ℝ))
      atTop (𝓝 (evalCLM ℝ x)) := by
  apply (tendsto_evalCLM_iff_eventuallyEq _ _).2
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [hn.ne']

end PointEvaluationNormsTest
