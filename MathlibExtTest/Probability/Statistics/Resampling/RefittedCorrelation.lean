/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Resampling.RefittedCorrelation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Refitting, ties, failures and finite sampling error -/

namespace MathlibExtTest.Probability.Statistics.RefittedCorrelation

open MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.Statistics.RefittedCorrelation

noncomputable section

private def up : Fin 2 → ℝ := ![0, 4]
private def down : Fin 2 → ℝ := ![4, 0]
private def below : Fin 2 → ℝ := ![0, -2]
private def fit (v : Fin 2 → ℝ) : Option (Fin 2 → ℝ) := some ![v 0, 2]

-- Unfold the public definition chain from a separate importing module, including the mean.
-- The fitted vectors on `up` and `down` are (0,2) and (4,2), respectively.
private theorem score_up : refittedScore? fit up = some 1 := by
  norm_num [refittedScore?, fit, signedPearson?, sxy, sampleMean,
    MathlibExt.Probability.Causality.popMean, up, Fin.sum_univ_two]

private theorem score_down : refittedScore? fit down = some 1 := by
  norm_num [refittedScore?, fit, signedPearson?, sxy, sampleMean_eq_sum_div, down, Fin.sum_univ_two]

private theorem score_below : refittedScore? fit below = some (-1) := by
  norm_num [refittedScore?, fit, signedPearson?, sxy, sampleMean_eq_sum_div, below, Fin.sum_univ_two]

private theorem frozen_down : refittedScore? (fun _ => fit up) down = some (-1) := by
  norm_num [refittedScore?, fit, signedPearson?, sxy, sampleMean_eq_sum_div, up, down,
    Fin.sum_univ_two]

-- The very same observed vector and one-draw input give different tails: refitting counts
-- a tie at +1, whereas freezing the observed prediction changes the draw's score to -1.
example : refittedUpperTail? (by decide : 0 < 1) fit up (fun _ => down) = some 1 ∧
    refittedUpperTail? (by decide : 0 < 1) (fun _ => fit up) up (fun _ => down) = some 0 := by
  constructor
  · norm_num [refittedUpperTail?, score_up, score_down, completeUpperTail?, rawUpperTail,
      ProbabilityTheory.empCDF]
  · have hx : refittedScore? (fun _ => fit up) up = some 1 := score_up
    norm_num [refittedUpperTail?, hx, frozen_down, completeUpperTail?, rawUpperTail,
      ProbabilityTheory.empCDF]

-- Three draws, two identical failures to exceed and one tie: neither dropping duplicates nor
-- using strict comparisons nor using the plus-one correction gives this value.
example : refittedUpperTail? (by decide : 0 < 3) fit up ![below, down, below] = some (1 / 3) := by
  have hd (i : Fin 3) : refittedScore? fit (![below, down, below] i) =
      some ((![-1, 1, -1] : Fin 3 → ℝ) i) := by
    fin_cases i <;> first | exact score_below | exact score_down
  have hits : (Finset.univ.filter fun i : Fin 3 =>
      (1 : ℝ) ≤ (![-1, 1, -1] : Fin 3 → ℝ) i).card = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    norm_num
  rw [refittedUpperTail_of_scores (by decide : 0 < 3) score_up hd, rawUpperTail_eq_count,
    hits] <;> norm_num

-- Defined zero is different from missing. These centered, nonconstant vectors are orthogonal.
example : signedPearson? (![-1, -1, 1, 1] : Fin 4 → ℝ) ![-1, 1, -1, 1] = some 0 := by
  norm_num [signedPearson?, sxy, sampleMean_eq_sum_div, Fin.sum_univ_succ]

example (x y : Fin 0 → ℝ) : signedPearson? x y = none := by
  simp [signedPearson?, sxy]

example (c d : ℝ) : signedPearson? (fun _ : Fin 1 => c) (fun _ => d) = none := by
  simp [signedPearson?, sxy, sampleMean_eq_sum_div]

-- Degeneracy on either side, even with a successful fitting procedure.
example : refittedScore? fit (![0, 0] : Fin 2 → ℝ) = none ∧
    refittedScore? (fun _ => some (![2, 2] : Fin 2 → ℝ)) up = none := by
  constructor <;>
    norm_num [refittedScore?, fit, signedPearson?, sxy, sampleMean_eq_sum_div, up, Fin.sum_univ_two]

-- The map succeeds on the observation but fails on the second draw, and vice versa.
private def restricted (v : Fin 2 → ℝ) : Option (Fin 2 → ℝ) := if v 0 = 4 then none else fit v

example : refittedUpperTail? (by decide : 0 < 2) restricted up ![up, down] = none := by
  rw [refittedUpperTail?, completeUpperTail_eq_none_iff]
  right
  refine ⟨1, ?_⟩
  norm_num [refittedScore?, restricted, down]

example : refittedUpperTail? (by decide : 0 < 1) restricted down (fun _ => up) = none := by
  rw [refittedUpperTail?, completeUpperTail_eq_none_iff]
  left
  norm_num [refittedScore?, restricted, down]

-- Check the conditional extraction itself, not just a public wrapper theorem.
example : completeUpperTail? (by decide : 0 < 2) (some 1) (fun _ => some 0) = some 0 := by
  norm_num [completeUpperTail?, rawUpperTail, ProbabilityTheory.empCDF]

-- With no exceedance the actual refitted statistic is zero, while the plus-one value is 1/3.
example : refittedUpperTail? (by decide : 0 < 2) fit up (fun _ => below) = some 0 ∧
    ProbabilityTheory.empiricalPValue 1 (fun _ : Fin 2 => -1) = 1 / 3 := by
  constructor
  · norm_num [refittedUpperTail?, score_up, score_below, completeUpperTail?, rawUpperTail,
      ProbabilityTheory.empCDF]
  · norm_num [ProbabilityTheory.empiricalPValue]

-- Conditional on the fixed threshold +1, sample two scores independently and uniformly
-- with replacement from {-1,+1}. The four ordered pairs have equal mass; the raw tail takes
-- values 0, 1/2, 1/2, 1. Its expectation is 1/2 and its variance is (1/2)(1-1/2)/2.
example :
    let s : Fin 2 → ℝ := ![-1, 1]
    let w : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4
    let a : Fin 2 × Fin 2 → ℝ := fun z => rawUpperTail (by decide : 0 < 2) 1 ![s z.1, s z.2]
    expectation w a = 1 / 2 ∧ variance w a = 1 / 8 := by
  let s : Fin 2 → ℝ := ![-1, 1]
  let w : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4
  let a : Fin 2 × Fin 2 → ℝ := fun z => rawUpperTail (by decide : 0 < 2) 1 ![s z.1, s z.2]
  change expectation w a = 1 / 2 ∧ variance w a = 1 / 8
  -- The indicators count exactly the coordinates labeled 1.
  have value (i j : Fin 2) : a (i, j) = ((i.val : ℝ) + j.val) / 2 := by
    change rawUpperTail (by decide : 0 < 2) 1 ![s i, s j] = _
    rw [rawUpperTail_eq_count, Finset.card_filter, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [s]
  have four (g : Fin 2 × Fin 2 → ℝ) : expectation w g =
      (1 / 4 * g (0, 0) + 1 / 4 * g (0, 1)) + (1 / 4 * g (1, 0) + 1 / 4 * g (1, 1)) := by
    unfold expectation
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, w]
  have mean : expectation w a = 1 / 2 := by
    rw [four, value 0 0, value 0 1, value 1 0, value 1 1]
    norm_num
  refine ⟨mean, ?_⟩
  rw [variance, mean, four, value 0 0, value 0 1, value 1 0, value 1 1]
  norm_num

-- Now draw both the observation and one comparison score independently from the same fair
-- two-point law. The event raw = 0 has probability 1/4, ruling out universal super-uniformity.
example :
    let s : Fin 2 → ℝ := ![-1, 1]
    expectation (fun _ : Fin 2 × Fin 2 => 1 / 4)
      (fun z => if rawUpperTail (by decide : 0 < 1) (s z.1) (fun _ => s z.2) = 0 then 1 else 0) =
        1 / 4 := by
  norm_num [expectation, rawUpperTail_eq_count, Finset.card_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_succ]

end

end MathlibExtTest.Probability.Statistics.RefittedCorrelation
