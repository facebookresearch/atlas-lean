/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.KnockoffTransferFDR
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Regression fixtures for finite knots, null signs, and the paired penalty. -/

open Finset
open MathlibExt.Probability.Statistics.MultipleTesting.Knockoff
open Domains.Biology.StatisticalGenetics.KnockoffTransfer

namespace DomainsTest.Biology.StatisticalGenetics.KnockoffTransfer

private noncomputable def target : Fin 4 → ℝ := ![0, -2, 3, -1]
private noncomputable def external : Fin 4 → ℝ := ![8, 4, -1, 0]

-- Neither an external nonzero target sign nor a zero-magnitude blend is
-- manufactured. The external sign of the third entry is deliberately negative.
example : linearReorder (1 / 2) target external = ![0, -3, 2, -1 / 2] ∧
    linearReorder 1 target external = ![0, -4, 1, 0] := by
  constructor <;> funext j <;> fin_cases j <;>
    norm_num [linearReorder, statisticSign, target, external]

private noncomputable def tied : Fin 3 → ℝ := ![1, 1, 0]

-- At q=1/2 the only observed nonzero knot qualifies, and both ties at
-- the threshold are included. A threshold over all positive reals has no minimum.
private theorem tied_threshold : knockoffThreshold 1 (1 / 2) tied = (1 : WithTop ℝ) := by
  have hs : (univ.filter fun j : Fin 3 => tied j ≠ 0 ∧
      ((↑(1 : ℕ) : ℝ) + (univ.filter fun i => tied i ≤ -|tied j|).card) /
        max ((univ.filter fun i => |tied j| ≤ tied i).card : ℝ) 1 ≤ 1 / 2) = {0, 1} := by
    ext j
    fin_cases j <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.card_filter, Fin.sum_univ_succ,
      Fin.sum_univ_zero] <;> norm_num [tied]
  rw [knockoffThreshold, hs]
  norm_num [tied]

example : knockoffSelection 1 (1 / 2) tied = {0, 1} := by
  ext j
  simp only [knockoffSelection, tied_threshold, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  fin_cases j <;> norm_num [tied]

private noncomputable def onePositive : Fin 2 → ℝ := ![1, 0]

example : knockoffThreshold 1 (1 / 2) onePositive = ⊤ ∧
    knockoffThreshold 0 (1 / 2) onePositive = (1 : WithTop ℝ) := by
  have hplus : (univ.filter fun j : Fin 2 => onePositive j ≠ 0 ∧
      ((↑(1 : ℕ) : ℝ) + (univ.filter fun i => onePositive i ≤ -|onePositive j|).card) /
        max ((univ.filter fun i => |onePositive j| ≤ onePositive i).card : ℝ) 1 ≤ 1 / 2) = ∅ := by
    ext j
    fin_cases j <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, Finset.card_filter, Fin.sum_univ_succ,
      Fin.sum_univ_zero] <;> norm_num [onePositive]
  have hzero : (univ.filter fun j : Fin 2 => onePositive j ≠ 0 ∧
      ((↑(0 : ℕ) : ℝ) + (univ.filter fun i => onePositive i ≤ -|onePositive j|).card) /
        max ((univ.filter fun i => |onePositive j| ≤ onePositive i).card : ℝ) 1 ≤ 1 / 2) = {0} := by
    ext j
    fin_cases j <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.card_filter, Fin.sum_univ_succ,
      Fin.sum_univ_zero] <;> norm_num [onePositive]
  constructor
  · rw [knockoffThreshold, hplus]
    simp
  · rw [knockoffThreshold, hzero]
    norm_num [onePositive]

-- The weights are positive, but they depend on the unmasked target signs.
-- Consequently the data-dependent map does not commute with a null swap.
private noncomputable def unsafeScale (w : Fin 1 → ℝ) : Fin 1 → ℝ :=
  scaleStatistics (fun j => if 0 < w j then 2 else 1) w

example : unsafeScale (flipSigns {0} ![(1 : ℝ)]) ≠
    flipSigns {0} (unsafeScale ![(1 : ℝ)]) := by
  intro he
  have hh := congrFun he 0
  norm_num [unsafeScale, scaleStatistics, flipSigns] at hh

private noncomputable def design : PairedDesign 1 2 :=
  ⟨fun _ => 7, fun j k _ => if j = 0 then (if k then 2 else 1) else (if k then 4 else 3)⟩
private noncomputable def fit : Fin 2 → Bool → ℝ :=
  fun j k => if j = 0 then (if k then -1 else 2) else (if k then 1 / 2 else 1)
private noncomputable def prior : Fin 2 → ℝ := ![2, 3]

-- Unequal weights across variables are allowed; a single weight is used on
-- both sides of a pair. A negative fitted coefficient distinguishes the
-- contrast of absolute coefficients from a signed subtraction.
example : pairedLassoObjective 2 prior (swapDesign {0} design) (swapCoefficients {0} fit) = 23 ∧
    coefficientStatistic (swapCoefficients {0} fit) = ![-1, 1 / 2] := by
  constructor
  · rw [pairedLassoObjective_swap]
    norm_num [pairedLassoObjective, prior, predict, design, fit, Fin.sum_univ_succ]
  · funext j
    fin_cases j <;> norm_num [coefficientStatistic, swapCoefficients, fit]

example : reciprocalPrior fit 0 = 20 / 61 ∧
    reciprocalPrior (0 : Fin 2 → Bool → ℝ) 1 = 20 := by
  norm_num [reciprocalPrior, fit]

-- The unequal absolute coefficients 2 and 1 must both contribute to the
-- shared pooled weight. A swap leaves the positive weight exactly 20/61.
example : reciprocalPrior (swapCoefficients {0} fit) 0 = 20 / 61 ∧
    0 < reciprocalPrior (swapCoefficients {0} fit) 0 := by
  obtain ⟨he, hp⟩ := reciprocalPrior_swap {0} fit
  rw [he]
  exact ⟨by norm_num [reciprocalPrior, fit], hp 0⟩

end DomainsTest.Biology.StatisticalGenetics.KnockoffTransfer
