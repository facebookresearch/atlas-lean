/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.Serfling
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Independence.InfinitePi

/-! # Serfling baseline, fitting and alert boundary tests -/

open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Domains.Biology.Epidemiology.Serfling

namespace DomainsTest.Biology.Epidemiology.Serfling

example (t : ℝ) : baseline (K := 0) 52 0 t = 0 := by
  simp [baseline]

private def linearCoefficients : Column 0 → ℝ
  | .inl j => if j = 0 then 10 else if j = 1 then 2 else 0
  | .inr j => Fin.elim0 j.1

example (t : ℝ) : baseline 52 linearCoefficients t = 10 + 2 * t := by
  simp [baseline, designRow, linearCoefficients, Fintype.sum_sum_type, Fin.sum_univ_three]
  ring

private def oneHarmonicCoefficients : Column 1 → ℝ
  | .inl _ => 0
  | .inr (_, b) => if b then 4 else 3

example : baseline 52 oneHarmonicCoefficients 0 = 3 := by
  norm_num [baseline, designRow, oneHarmonicCoefficients, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ]

private def quadraticCoefficients : Column 0 → ℝ
  | .inl j => if j = 2 then 3 else 0
  | .inr j => Fin.elim0 j.1

example : baseline 52 quadraticCoefficients 2 = 0 := by
  norm_num [baseline, designRow, quadraticCoefficients, Fintype.sum_sum_type, Fin.sum_univ_three]

example : baseline 52 quadraticCoefficients 2 true = 12 := by
  norm_num [baseline, designRow, quadraticCoefficients, Fintype.sum_sum_type, Fin.sum_univ_three]

example : residualSumSquares 52 (fun i : Fin 2 => (i : ℝ))
    (fun i => 10 + 2 * (i : ℝ)) linearCoefficients = 0 := by
  simp [residualSumSquares, baseline, designRow, linearCoefficients,
    Fintype.sum_sum_type, Fin.sum_univ_three]

example : ∃ β : Column 3 → ℝ,
    ∀ γ : Column 3 → ℝ, residualSumSquares 52 (fun i : Fin 0 => Fin.elim0 i)
      (fun i => Fin.elim0 i) β ≤ residualSumSquares 52 (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) γ :=
  exists_leastSquares 52 _ _

private theorem median_quantile : cdfQuantile (gaussianReal 0 1) (1 / 2) = 0 := by
  rw [← cdf_gaussianReal_zero,
    cdfQuantile_cdf_of_strictMono _ (strictMono_cdf_gaussianReal 0 one_ne_zero)]

example (m σ : ℝ) : ¬alert (1 / 2) m σ m := by
  unfold alert
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, median_quantile]
  simp

example : alert (1 / 2) 10 1 11 := by
  norm_num [alert, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, median_quantile]

example : ¬alert (1 / 2) 10 1 9 := by
  norm_num [alert, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, median_quantile]

example : excessCount (range 3) (1 / 2) 1 (fun _ => 0)
    (fun t => if t = 0 then 3 else if t = 1 then -2 else 0) = 3 := by
  norm_num [excessCount, alert, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    median_quantile, sum_range_succ]

example (α σ : ℝ) (m y : ℕ → ℝ) : excessCount ∅ α σ m y = 0 := by
  simp [excessCount]

/-- A concrete nondegenerate normal observation realizes the oracle size statement. -/
example : (gaussianReal 0 1).real {x : ℝ | alert (1 / 2) 10 1 (10 + x)} = 1 / 2 := by
  have hε : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ((1 : ℝ≥0) ^ 2)) (gaussianReal 0 1) := by
    refine ⟨measurable_id.aemeasurable, ?_⟩
    simp
  exact measureReal_alert (by norm_num : 0 < (1 : ℝ≥0)) hε (by norm_num) 10

/-- Degenerate noise gives zero, not positive `α`: it must not satisfy an oracle size claim
without the positive-standard-deviation hypothesis. -/
example : (gaussianReal 0 0).real {x : ℝ | alert (1 / 2) 10 0 (10 + x)} = 0 := by
  simp [gaussianReal_zero_var, alert]

/-- The full model has a concrete realization with independent Gaussian coordinates,
including the zero-variance case. -/
example (β : Column 1 → ℝ) (σ : ℝ≥0) :
    IsModel (Measure.infinitePi fun _ : ℕ => gaussianReal 0 (σ ^ 2)) 52 β σ
      (fun t ω => baseline 52 β (t + 1) + ω t) (fun t ω => ω t) := by
  refine ⟨by norm_num, fun _ _ => rfl, fun t => ?_, ?_⟩
  · exact ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval _ t⟩
  · exact iIndepFun_infinitePi (X := fun _ : ℕ => (id : ℝ → ℝ)) fun _ => measurable_id

example {K n : ℕ} (P : ℝ) (time : Fin n → ℝ) :
    residualSumSquares P time (fun _ => 0) (fit (K := K) P time (fun _ => 0)) = 0 := by
  apply le_antisymm
  · simpa [residualSumSquares, baseline] using
      fit_minimizes P time (fun _ => 0) (0 : Column K → ℝ)
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

example : Complex.arg (⟨0, 0⟩ : ℂ) = 0 :=
  Complex.arg_zero

example : Complex.arg (⟨-1, 0⟩ : ℂ) = Real.pi := by
  rw [show (⟨-1, 0⟩ : ℂ) = (-1 : ℂ) from Complex.ext (by simp) (by simp)]
  exact Complex.arg_neg_one

/-- For a lower-than-median quantile, an alert can occur below the baseline; the excess
count must still clip a negative deviation to zero. -/
example : ∃ y : ℝ, y < 0 ∧ alert (3 / 4) 0 1 y ∧
    excessCount {0} (3 / 4) 1 (fun _ => 0) (fun _ => y) = 0 := by
  let z := cdfQuantile (gaussianReal 0 1) (1 / 4)
  have hpos : 0 < cdfQuantile (gaussianReal 0 1) (3 / 4) :=
    cdfQuantile_gaussianReal_pos (by norm_num)
  have hodd : z = -cdfQuantile (gaussianReal 0 1) (3 / 4) := by
    convert cdfQuantile_gaussianReal_one_sub (3 / 4) using 1; norm_num [z]
  have hz : z < 0 := by rw [hodd]; linarith
  have hy : z / 2 < 0 := by linarith
  have ha : alert (3 / 4) 0 1 (z / 2) := by
    unfold alert
    rw [show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num, mul_one, zero_add]
    change z < z / 2
    linarith
  refine ⟨z / 2, hy, ha, ?_⟩
  simp [excessCount, ha, max_eq_right hy.le]

end DomainsTest.Biology.Epidemiology.Serfling
