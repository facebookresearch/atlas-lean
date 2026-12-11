/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import MathlibExt.Analysis.Calculus.SmoothUnitInterval

open Set Filter Real Real.SmoothUnitInterval
open scoped Topology ContDiff

local notation "J" => Icc (0 : ℝ) 1
local notation "extJ" => IccExtend (zero_le_one : (0 : ℝ) ≤ 1)

private def identityOnInterval : SmoothUnitInterval := ofContDiffOn contDiffOn_id

-- The clamped representative is constant beyond the endpoints, but the within-derivative of
-- the identity is one at *both* endpoints, as it is in the interior.
private theorem identity_jet_one (x : J) : jet identityOnInterval 1 x = 1 := by
  change iteratedDerivWithin 1 _ J x = 1
  rw [iteratedDerivWithin_one]
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Icc_zero_one _ x.2)
  exact (hasDerivWithinAt_id _ _).congr (fun _ ht => IccExtend_of_mem _ _ ht)
    (IccExtend_val _ _ x)

example : jet identityOnInterval 1 ⟨0, le_rfl, zero_le_one⟩ = 1 ∧
    jet identityOnInterval 1 ⟨1, zero_le_one, le_rfl⟩ = 1 :=
  ⟨identity_jet_one _, identity_jet_one _⟩

-- The identity is analytic within the interval even where its clamped extension has a corner.
example (x : J) : AnalyticWithinAt ℝ (extJ identityOnInterval) J x :=
  (analyticAt_id (𝕜 := ℝ) (z := (x : ℝ))).analyticWithinAt.congr
    (fun _ ht => IccExtend_of_mem _ _ ht) (IccExtend_val _ _ x)

example : BaireSpace SmoothUnitInterval := inferInstance

private noncomputable def smallPower (n : ℕ) : SmoothUnitInterval :=
  ofContDiffOn (g := fun t => t ^ (n + 1) / ((n : ℝ) + 1))
    ((contDiff_id.pow (n + 1)).div_const _).contDiffOn

-- These polynomials tend uniformly to zero as functions, but their left derivatives at one
-- are all one. Thus order-zero uniform convergence alone cannot give the smooth topology.
private theorem smallPower_uniform : Tendsto (fun n => jet (smallPower n) 0) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  have hden : 0 ≤ (n : ℝ) + 1 := by positivity
  have hnonneg := div_nonneg (pow_nonneg x.2.1 (n + 1)) hden
  simp only [jet_zero_apply, smallPower, ofContDiffOn_apply, Real.norm_eq_abs,
    abs_of_nonneg hnonneg]
  exact div_le_div_of_nonneg_right (pow_le_one₀ x.2.1 x.2.2) hden

private def zeroFunction : SmoothUnitInterval :=
  ofContDiffOn (g := fun _ => 0) contDiff_const.contDiffOn

private theorem smallPower_slope (n : ℕ) : jet (smallPower n) 1 ⟨1, zero_le_one, le_rfl⟩ = 1 := by
  change iteratedDerivWithin 1 _ J 1 = 1
  rw [iteratedDerivWithin_one]
  have h := ((hasDerivAt_pow (n + 1) (1 : ℝ)).div_const ((n : ℝ) + 1)).hasDerivWithinAt (s := J)
  have hd := h.congr (f₁ := extJ (smallPower n)) (fun _ hx => IccExtend_of_mem _ _ hx)
    (IccExtend_right _ _)
  simpa [Nat.cast_add_one, div_self (show (n : ℝ) + 1 ≠ 0 by positivity)] using
    hd.derivWithin (uniqueDiffOn_Icc_zero_one 1 ⟨zero_le_one, le_rfl⟩)

example : ¬ Tendsto smallPower atTop (𝓝 zeroFunction) := by
  intro h
  let right : J := ⟨1, zero_le_one, le_rfl⟩
  have hl : Tendsto (fun n => jet (smallPower n) 1 right) atTop (𝓝 (jet zeroFunction 1 right)) :=
    ((continuous_eval_const right).tendsto (jet zeroFunction 1)).comp
      (Real.SmoothUnitInterval.tendsto_iff.mp h 1)
  have hzero : jet zeroFunction 1 right = 0 := by
    change iteratedDerivWithin 1 _ J _ = 0
    rw [iteratedDerivWithin_one]
    exact (hasDerivWithinAt_const _ _ 0).derivWithin (uniqueDiffOn_Icc_zero_one _ right.2)
  rw [hzero] at hl
  have hbad : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [right, smallPower_slope] using hl
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hbad)

-- A smooth germ whose Taylor coefficients all vanish can nevertheless fail to be analytic:
-- the Taylor series sums to zero, but the function is positive immediately to the right.
private noncomputable def flat (t : ℝ) := expNegInvGlue (t - 1 / 2)

private theorem flat_smooth : ContDiff ℝ ∞ flat :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

private noncomputable def halfPoint : J := ⟨1 / 2, by norm_num, by norm_num⟩

example (n : ℕ) : jet (ofContDiffOn flat_smooth.contDiffOn) n halfPoint = 0 := by
  change iteratedDerivWithin n _ J _ = 0
  have heq : EqOn (extJ (ofContDiffOn flat_smooth.contDiffOn)) flat J :=
    fun _ hx => IccExtend_of_mem _ _ hx
  rw [iteratedDerivWithin_congr heq halfPoint.2, iteratedDerivWithin_eq_iteratedDeriv
    uniqueDiffOn_Icc_zero_one (flat_smooth.of_le (by simp)).contDiffAt halfPoint.2]
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic (halfPoint : ℝ))
    (flat_smooth.of_le (by simp)).contDiffAt (mem_Iic.mpr le_rfl)]
  have hleft : EqOn flat (fun _ => 0) (Iic (halfPoint : ℝ)) :=
    fun _ ht => expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht)
  rw [iteratedDerivWithin_congr hleft (mem_Iic.mpr le_rfl), iteratedDerivWithin_const]
  simp

example : ¬ AnalyticWithinAt ℝ (extJ (ofContDiffOn flat_smooth.contDiffOn)) J halfPoint := by
  intro h
  have heq : EqOn flat (extJ (ofContDiffOn flat_smooth.contDiffOn)) J :=
    fun _ hx => (IccExtend_of_mem zero_le_one (ofContDiffOn flat_smooth.contDiffOn) hx).symm
  obtain ⟨p, hp⟩ := h.congr heq (heq halfPoint.2)
  have hJ : J ∈ 𝓝 (halfPoint : ℝ) :=
    Icc_mem_nhds (by norm_num [halfPoint]) (by norm_num [halfPoint])
  have ha : AnalyticAt ℝ flat (halfPoint : ℝ) :=
    ⟨p, (hasFPowerSeriesWithinAt_iff_of_nhds flat p hJ).mp hp⟩
  have htranslate : AnalyticAt ℝ (fun z : ℝ => z + 1 / 2) 0 := analyticAt_id.add analyticAt_const
  have ha' : AnalyticAt ℝ flat ((fun z : ℝ => z + 1 / 2) 0) := by simpa [halfPoint] using ha
  apply expNegInvGlue.not_analyticAt_zero
  simpa [Function.comp_def, flat] using ha'.comp (f := fun z : ℝ => z + 1 / 2) htranslate
