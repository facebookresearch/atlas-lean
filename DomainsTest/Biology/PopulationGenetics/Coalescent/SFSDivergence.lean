/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Boundary and nonconstant-history checks for the one-site SFS law -/

public section

open Finset MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS KingmanBlockCounting
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.SFSDivergence

private theorem unit_ok : Admissible (fun _ => 1) := by
  refine ⟨fun _ _ => zero_lt_one, fun _ _ => intervalIntegrable_const, ?_⟩
  simpa [cumRate] using exp_neg_integrableOn_Ioi 0 (b := 1) zero_lt_one

-- Two leaves are the one-point boundary, not the empty or a two-point spectrum.
example : siteLaw (fun _ => 1) 2 {0} = 1 := by
  rw [siteLaw_singleton, siteMass_two unit_ok, ENNReal.ofReal_one]

-- The signed first-wait coefficients differ for singleton and doubleton classes.
example : classWeight 3 1 2 = 3 / 2 ∧ classWeight 3 1 3 = 3 / 2 ∧
    classWeight 3 2 2 = 3 / 2 ∧ classWeight 3 2 3 = -(3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [classWeight, Fin.sum_univ_succ, sfsKernel, blockCountingRightEigen,
      blockCountingLeftEigen, Matrix.of_apply, Nat.choose, Nat.ascFactorial, Nat.descFactorial,
      Nat.factorial, Fin.val_last]

private theorem unit_epoch_three : epochMean (fun _ => 1) 3 3 = 1 / 3 := by
  have h : ∀ t : ℝ, tavareProb 3 3 (cumRate (fun _ => 1) t) = Real.exp ((-3) * t) := by
    intro t
    norm_num [cumRate, tavareProb, Nat.ascFactorial, Nat.descFactorial, Nat.factorial]
    ring_nf
  rw [epochMean, show (fun t => tavareProb 3 3 (cumRate (fun _ => 1) t)) = _ from funext h,
    integral_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0]
  norm_num

private theorem unit_epoch_two : epochMean (fun _ => 1) 3 2 = 1 := by
  have h : ∀ t : ℝ, tavareProb 3 2 (cumRate (fun _ => 1) t) =
      3 / 2 * (Real.exp ((-1) * t) - Real.exp ((-3) * t)) := by
    intro t
    rw [tavareProb, show (Icc 2 3 : Finset ℕ) = {2, 3} by decide, sum_pair (by decide)]
    norm_num [cumRate, Nat.ascFactorial, Nat.descFactorial, Nat.factorial]
    ring_nf
  have hi (a : ℝ) (ha : 0 < a) := exp_neg_integrableOn_Ioi 0 ha
  rw [epochMean, show (fun t => tavareProb 3 2 (cumRate (fun _ => 1) t)) = _ from funext h,
    integral_const_mul, integral_sub (hi 1 (by norm_num)) (hi 3 (by norm_num)),
    integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0,
    integral_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0]
  norm_num

/-- Normalization of the actual three-leaf unit-size law: the singleton class has mass
`2/3` and the doubleton class `1/3`. The raw branch lengths are `2` and `1`. -/
theorem unit_siteMass_three : siteMass (fun _ => 1) 3 0 = 2 / 3 ∧
    siteMass (fun _ => 1) 3 1 = 1 / 3 := by
  have l (b : ℕ) : classLength (fun _ => 1) 3 b =
      sfsKernel 3 b 2 * 1 + sfsKernel 3 b 3 * (1 / 3) := by
    rw [classLength, variableSFS, show (Icc 2 3 : Finset ℕ) = {2, 3} by decide,
      sum_pair (by decide), unit_epoch_two, unit_epoch_three]
    norm_num
  constructor <;> norm_num [siteMass, totalLength, Fin.sum_univ_succ, l, sfsKernel, Nat.choose]

private def grid : BottleneckFamily 1 3 where
  recent_pos := by decide
  older_pos := by decide
  start j := if j = 3 then 4 else j
  start_zero := by simp
  start_lt j hj := by
    have : j ≤ 2 := by omega
    interval_cases j <;> norm_num
  recentSize _ := 1
  size_pos _ _ := zero_lt_one
  smallest _ _ := le_rfl
  height := 3
  above := by norm_num
  delta := 2
  delta_pos := by norm_num

-- Starts 0,1,2,4: the two finite older durations are 1 and 2.
example : ¬ grid.EquallySpaced := by
  rintro ⟨s, _, hs⟩
  have h₁ := hs 1 (by decide) (by decide)
  have h₂ := hs 2 (by decide) (by decide)
  norm_num [grid] at h₁ h₂
  linarith

private def early : Fin 3 → Bool := fun i => decide (i.val = 0)
private def late : Fin 3 → Bool := fun i => decide (i.val ≠ 0)

-- These two members cross: neither pointwise order can be inferred for Lemma 2.
example : (grid.history late).size 1 < (grid.history early).size 1 ∧
    (grid.history early).size 3 < (grid.history late).size 3 := by
  constructor <;> norm_num [grid, BottleneckFamily.history, BottleneckFamily.jumpsThrough,
    early, late, sum_range_succ]

-- The final epoch includes its left endpoint and continues indefinitely.
example {t : ℝ} (ht : 4 ≤ t) : (grid.history late).sizeFn t = 7 := by
  rw [(grid.history late).sizeFn_eq (j := 3) (by decide) (by simpa [grid,
    BottleneckFamily.history] using ht) (by omega)]
  norm_num [grid, BottleneckFamily.history, BottleneckFamily.jumpsThrough, late, sum_range_succ]

-- Exponential attenuation uses the whole pair count: at m=3 it is exp(-3), not exp(-1).
example : |firstCoalMean (grid.history early).sizeFn 3 - firstCoalMean (grid.history late).sizeFn 3|
    ≤ 2 * Real.exp (-3) := by
  have h := grid.abs_firstCoalMean_sub_le early late (m := 3) (by decide)
  norm_num [BottleneckFamily.epsilon, BottleneckFamily.duration, grid, Nat.choose] at h ⊢
  exact h

end DomainsTest.Biology.PopulationGenetics.Coalescent.SFSDivergence
