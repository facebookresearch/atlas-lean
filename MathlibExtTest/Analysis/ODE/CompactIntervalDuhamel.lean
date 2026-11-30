/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.CompactIntervalDuhamel

open Set MathlibExt.Analysis.ODE

private noncomputable def input (t : ℝ) : ℝ := 2 * t + 1
private noncomputable def clamp (t : ℝ) : ℝ := input (min (max t (-1)) 2)
private noncomputable def expected (t : ℝ) : ℝ := 3 + 2 * (t ^ 2 + t)

-- A = 0, B = 2 · id, x₀ = 3, and [a,b] = [-1,2].
private noncomputable def formula (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (NormedSpace.exp ((t - (-1)) • (0 : ℝ →L[ℝ] ℝ))) 3 +
    ∫ s in (-1 : ℝ)..t, (NormedSpace.exp ((t - s) • (0 : ℝ →L[ℝ] ℝ)))
      ((2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) (u s))

private theorem expected_deriv (t : ℝ) : HasDerivAt expected (2 * input t) t := by
  unfold expected input
  convert (((hasDerivAt_id t).pow 2).add (hasDerivAt_id t)).const_mul 2 |>.const_add 3 using 1 <;>
    norm_num

private theorem formula_zero (u : ℝ → ℝ) : formula u = fun t => 3 + ∫ s in (-1 : ℝ)..t, 2 * u s := by
  funext t
  simp [formula, smul_eq_mul]

-- Evaluate the variation-of-constants integral by an independently computed antiderivative.
private theorem formula_input (t : ℝ) : formula input t = expected t := by
  have hc : Continuous (fun s => 2 * input s) := by unfold input; fun_prop
  have h0 : expected (-1) = 3 := by norm_num [expected]
  rw [formula_zero]
  change 3 + (∫ s in (-1 : ℝ)..t, 2 * input s) = expected t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => expected_deriv s)
    (hc.intervalIntegrable _ _), h0]
  ring

example : formula input (-1) = 3 ∧ formula input 2 = 15 := by
  norm_num [formula_input, expected]

example : HasDerivWithinAt (formula input) (-2) (Icc (-1) 2) (-1) ∧
    HasDerivWithinAt (formula input) 10 (Icc (-1) 2) 2 := by
  rw [show formula input = expected from funext formula_input]
  constructor
  · convert (expected_deriv (-1)).hasDerivWithinAt (s := Icc (-1) 2) using 1
    norm_num [input]
  · convert (expected_deriv 2).hasDerivWithinAt (s := Icc (-1) 2) using 1
    norm_num [input]

-- Scalar uniqueness follows independently by comparing derivatives on the convex interval.
example (y : ℝ → ℝ) (h0 : y (-1) = 3)
    (hy : ∀ t ∈ Icc (-1) 2, HasDerivWithinAt y (2 * input t) (Icc (-1) 2) t) :
    EqOn y (formula input) (Icc (-1) 2) := by
  rw [show formula input = expected from funext formula_input]
  have hdiff : UniqueDiffOn ℝ (Icc (-1 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  refine (convex_Icc (-1 : ℝ) 2).eqOn_of_fderivWithin_eq
    (fun t ht => (hy t ht).differentiableWithinAt)
    (fun t _ => (expected_deriv t).differentiableAt.differentiableWithinAt)
    hdiff (fun t ht => ?_) (left_mem_Icc.mpr (by norm_num)) (by norm_num [h0, expected])
  rw [(hy t ht).hasFDerivWithinAt.fderivWithin (hdiff t ht),
    (expected_deriv t).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hdiff t ht)]

example : clamp (-3) = -1 ∧ clamp 0 = 1 ∧ clamp 4 = 5 := by
  norm_num [clamp, input, min_def, max_def]

example (t : ℝ) : HasDerivAt (formula clamp) (2 * clamp t) t := by
  have hc : Continuous (fun s => 2 * clamp s) := by unfold clamp input; fun_prop
  rw [formula_zero]
  exact (hc.integral_hasStrictDerivAt (-1) t).hasDerivAt.const_add 3

private theorem formula_clamp : EqOn (formula clamp) (formula input) (Icc (-1) 2) := by
  intro t ht
  unfold formula
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  simp only [clamp, max_eq_left hs.1, min_eq_left (hs.2.trans ht.2)]

-- Another continuous extension is the affine input itself. Agreement need not persist past b.
example : formula clamp 3 = 25 ∧ formula input 3 = 27 := by
  have hc : Continuous (fun s => 2 * clamp s) := by unfold clamp input; fun_prop
  have h2 : formula clamp 2 = 15 :=
    (formula_clamp (right_mem_Icc.mpr (by norm_num))).trans (by norm_num [formula_input, expected])
  have h23 : (∫ s in (2 : ℝ)..3, 2 * clamp s) = 10 := by
    calc
      _ = ∫ _ in (2 : ℝ)..3, (10 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hs
        change 2 * clamp s = 10
        have hs' : clamp s = 5 := by
          unfold clamp
          rw [max_eq_left (by linarith [hs.1]), min_eq_right hs.1]
          norm_num [input]
        norm_num [hs']
      _ = _ := by norm_num
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable (-1) 2) (hc.intervalIntegrable 2 3)
  rw [formula_zero] at h2
  constructor
  · rw [formula_zero]
    linarith
  · norm_num [formula_input, expected]

-- At a = b = 1 only the initial value matters, even for a curve with a corner at 1.
example (t : ℝ) : input (min (max t 1) 1) = 3 := by
  rw [min_eq_right (le_max_right _ _)]
  norm_num [input]

example : EqOn (fun t : ℝ => |t - 1| + 4)
    (fun t => (NormedSpace.exp ((t - 1) • (1 : ℝ →L[ℝ] ℝ))) 4 +
      ∫ s in (1 : ℝ)..t, (NormedSpace.exp ((t - s) • (1 : ℝ →L[ℝ] ℝ))) (input s))
    (Icc 1 1) := by
  intro t ht
  have : t = 1 := le_antisymm ht.2 ht.1
  subst t
  simp

-- A = B = id, u = -1, and x₀ = 1 give the equilibrium x(t) = 1.
-- Both exponential terms matter: the forced term cancels the homogeneous growth.
example (t : ℝ) : (NormedSpace.exp ((t - 1) • (1 : ℝ →L[ℝ] ℝ))) 1 +
    (∫ s in (1 : ℝ)..t, (NormedSpace.exp ((t - s) • (1 : ℝ →L[ℝ] ℝ))) (-1)) = 1 := by
  have hkernel (r : ℝ) : NormedSpace.exp (r • (1 : ℝ →L[ℝ] ℝ)) =
      Real.exp r • (1 : ℝ →L[ℝ] ℝ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.map_exp (algebraMap ℝ (ℝ →L[ℝ] ℝ)) (continuous_algebraMap _ _) r).symm
  have hderiv (s : ℝ) : HasDerivAt (fun s => Real.exp (t - s)) (-Real.exp (t - s)) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (t - s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hc : Continuous (fun s => -Real.exp (t - s)) := by fun_prop
  simp only [hkernel, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, mul_neg]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hc.intervalIntegrable _ _), sub_self, Real.exp_zero]
  ring

-- A public-API client can compare the clamped trajectory with any interval-only solution.
example (y : ℝ → ℝ) (h0 : y (-1) = 3)
    (hy : ∀ t ∈ Icc (-1) 2, HasDerivWithinAt y (2 * input t) (Icc (-1) 2) t) :
    EqOn y (formula clamp) (Icc (-1) 2) := by
  have hu : Continuous input := by unfold input; fun_prop
  obtain ⟨_, _, huniq, _, _, _, _, hz, _⟩ := variation_of_constants_on_Icc
    (0 : ℝ →L[ℝ] ℝ) ((2 : ℝ) • (1 : ℝ →L[ℝ] ℝ))
    (by norm_num : (-1 : ℝ) ≤ 2) input hu.continuousOn 3
  have h := huniq y h0 (fun _ t ht => by simpa [smul_eq_mul] using hy t ht)
  exact h.trans hz.symm

-- On a singleton, uniqueness needs the initial value but no derivative of the corner curve.
example : EqOn (fun t : ℝ => |t - 1| + 4)
    (fun t => (NormedSpace.exp ((t - 1) • (1 : ℝ →L[ℝ] ℝ))) 4 +
      ∫ s in (1 : ℝ)..t, (NormedSpace.exp ((t - s) • (1 : ℝ →L[ℝ] ℝ))) (input s))
    (Icc 1 1) := by
  have hu : Continuous input := by unfold input; fun_prop
  obtain ⟨_, _, huniq, _⟩ := variation_of_constants_on_Icc
    (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ) (le_refl (1 : ℝ)) input hu.continuousOn 4
  simpa only [one_apply_eq_self] using
    huniq (fun t => |t - 1| + 4) (by simp) (fun h => (lt_irrefl _ h).elim)

-- At the left endpoint of [1, 2], the equilibrium trajectory has slope zero within the interval.
example : HasDerivWithinAt
    (fun t : ℝ => (NormedSpace.exp ((t - 1) • (1 : ℝ →L[ℝ] ℝ))) 1 +
      ∫ s in (1 : ℝ)..t, (NormedSpace.exp ((t - s) • (1 : ℝ →L[ℝ] ℝ))) (-1))
    0 (Icc 1 2) 1 := by
  have hab : (1 : ℝ) < 2 := by norm_num
  obtain ⟨_, hderiv, _⟩ := variation_of_constants_on_Icc
    (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ) hab.le (fun _ => (-1 : ℝ)) continuousOn_const 1
  simpa using hderiv hab 1 (left_mem_Icc.mpr hab.le)
