/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SelectedMeans
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.StatisticalGenetics.SelectedMeans

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SelectedMeansWanted
open WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
open scoped ENNReal BigOperators

/-- Fair-coin marginal on `Fin 2`: each point has mass `ofReal (1 / 2)`. -/
private noncomputable def μ₀ : Measure (Fin 2) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1

/-- Product coin-flip measure on two bits. -/
private noncomputable def μ : Measure (Fin 2 × Fin 2) := μ₀.prod μ₀

/-- Regressor values by first bit: `![1, 3]` for `0`, `![2, 2]` for `1`. -/
private def X' : Fin 2 → Fin 2 → ℝ := fun i => if i = 0 then ![1, 3] else ![2, 2]

/-- Residual values by second bit: `![-1]` for `0`, `![1]` for `1`. -/
private def E' : Fin 2 → Fin 1 → ℝ := fun j => if j = 0 then ![-1] else ![1]

/-- Regressors on the product space, depending on the first bit. -/
private def X : Fin 2 × Fin 2 → Fin 2 → ℝ := fun ω => X' ω.1

/-- Residual on the product space, depending on the second bit. -/
private def E : Fin 2 × Fin 2 → Fin 1 → ℝ := fun ω => E' ω.2

/-- Selection density favoring the second regressor value. -/
private noncomputable def w : (Fin 2 → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (v 0 - 1 / 2)

/-- Intercept. -/
private def a : Fin 1 → ℝ := ![5]

/-- Regression coefficients, both nonzero. -/
private def B : Matrix (Fin 1) (Fin 2) ℝ := fun _ => ![7, 11]

private theorem hμ₀_univ : μ₀ Set.univ = 1 := by
  simp only [μ₀, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private instance : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩

/-- The product measure unfolded as four weighted Dirac masses. -/
private theorem hμ_expand : μ
    = (ENNReal.ofReal (1 / 4) • Measure.dirac (0, 0) + ENNReal.ofReal (1 / 4) • Measure.dirac (0, 1))
      + (ENNReal.ofReal (1 / 4) • Measure.dirac (1, 0) + ENNReal.ofReal (1 / 4) • Measure.dirac (1, 1)) := by
  have hc : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
  simp only [μ, μ₀, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_add, ← smul_assoc, smul_eq_mul, hc]
  ac_rfl

private theorem X_pair (i j : Fin 2) : X (i, j) = X' i := rfl

private theorem E_pair (i j : Fin 2) : E (i, j) = E' j := rfl

private theorem hX'0 : X' 0 = ![1, 3] := by simp [X']

private theorem hX'1 : X' 1 = ![2, 2] := by simp [X']

private theorem hE'0 : E' 0 = ![-1] := by simp [E']

private theorem hE'1 : E' 1 = ![1] := by simp [E']

private theorem hw0 : w ![1, 3] = ENNReal.ofReal (1 / 2 : ℝ) := by
  simp only [w, Matrix.cons_val_zero]
  congr 1
  norm_num

private theorem hw1 : w ![2, 2] = ENNReal.ofReal (3 / 2 : ℝ) := by
  simp only [w, Matrix.cons_val_zero]
  congr 1
  norm_num

private theorem hw0_toReal : (w ![1, 3]).toReal = 1 / 2 := by
  rw [hw0]
  exact ENNReal.toReal_ofReal (by norm_num)

private theorem hw1_toReal : (w ![2, 2]).toReal = 3 / 2 := by
  rw [hw1]
  exact ENNReal.toReal_ofReal (by norm_num)

private theorem ha0 : a 0 = 5 := rfl

private theorem hB00 : B 0 0 = 7 := rfl

private theorem hB01 : B 0 1 = 11 := rfl

/-- Any real function is integrable over a weighted Dirac mass. -/
private theorem integrable_piece (f : Fin 2 × Fin 2 → ℝ) (z : Fin 2 × Fin 2) :
    Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac z) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem hX : Measurable X := measurable_of_finite X

private theorem hE : Measurable E := measurable_of_finite E

private theorem hind : IndepFun X E μ := by
  show IndepFun (fun ω => X' ω.1) (fun ω => E' ω.2) (μ₀.prod μ₀)
  exact ProbabilityTheory.indepFun_prod (measurable_of_finite X') (measurable_of_finite E')

private theorem hw : Measurable w := by
  have hsub : Measurable (fun v : Fin 2 → ℝ => v 0 - 1 / 2) :=
    (measurable_pi_apply (0 : Fin 2)).sub_const (1 / 2)
  exact Measurable.ennreal_ofReal hsub

private theorem hfm : Measurable fun ω : Fin 2 × Fin 2 => w (X ω) := hw.comp hX

private theorem hw_lt_top : ∀ᵐ ω ∂μ, w (X ω) < ⊤ := by
  refine Filter.Eventually.of_forall fun ω => ?_
  simp only [w]
  exact ENNReal.ofReal_lt_top

private theorem hEint0 : Integrable (fun ω => E ω 0) μ := by
  rw [hμ_expand]
  exact ((integrable_piece _ _).add_measure (integrable_piece _ _)).add_measure
    ((integrable_piece _ _).add_measure (integrable_piece _ _))

private theorem hEzero0 : (∫ ω, E ω 0 ∂μ) = 0 := by
  have e00 := integrable_piece (fun ω : Fin 2 × Fin 2 => E ω 0) (0, 0)
  have e01 := integrable_piece (fun ω : Fin 2 × Fin 2 => E ω 0) (0, 1)
  have e10 := integrable_piece (fun ω : Fin 2 × Fin 2 => E ω 0) (1, 0)
  have e11 := integrable_piece (fun ω : Fin 2 × Fin 2 => E ω 0) (1, 1)
  simp only [hμ_expand, integral_add_measure (e00.add_measure e01) (e10.add_measure e11),
    integral_add_measure e00 e01, integral_add_measure e10 e11,
    integral_smul_measure, integral_dirac, smul_eq_mul, E_pair, hE'0, hE'1,
    Matrix.cons_val_zero,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  norm_num

private theorem hnorm : (∫⁻ ω, w (X ω) ∂μ) = 1 := by
  simp only [hμ_expand, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, X_pair, hX'0, hX'1, hw0, hw1]
  norm_num [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

private theorem hXint0 : Integrable (fun ω => X ω 0) (selectedMeasure μ X w) := by
  rw [show selectedMeasure μ X w = μ.withDensity (fun ω => w (X ω)) from rfl,
    integrable_withDensity_iff hfm hw_lt_top, hμ_expand]
  exact ((integrable_piece _ _).add_measure (integrable_piece _ _)).add_measure
    ((integrable_piece _ _).add_measure (integrable_piece _ _))

private theorem hXint1 : Integrable (fun ω => X ω 1) (selectedMeasure μ X w) := by
  rw [show selectedMeasure μ X w = μ.withDensity (fun ω => w (X ω)) from rfl,
    integrable_withDensity_iff hfm hw_lt_top, hμ_expand]
  exact ((integrable_piece _ _).add_measure (integrable_piece _ _)).add_measure
    ((integrable_piece _ _).add_measure (integrable_piece _ _))

private theorem hX0mean : (∫ ω, X ω 0 ∂selectedMeasure μ X w) = 7 / 4 := by
  have e00 := integrable_piece (fun ω : Fin 2 × Fin 2 => (w (X ω)).toReal * X ω 0) (0, 0)
  have e01 := integrable_piece (fun ω : Fin 2 × Fin 2 => (w (X ω)).toReal * X ω 0) (0, 1)
  have e10 := integrable_piece (fun ω : Fin 2 × Fin 2 => (w (X ω)).toReal * X ω 0) (1, 0)
  have e11 := integrable_piece (fun ω : Fin 2 × Fin 2 => (w (X ω)).toReal * X ω 0) (1, 1)
  rw [show selectedMeasure μ X w = μ.withDensity (fun ω => w (X ω)) from rfl,
    integral_withDensity_eq_integral_toReal_smul hfm hw_lt_top]
  simp only [hμ_expand, integral_add_measure (e00.add_measure e01) (e10.add_measure e11),
    integral_add_measure e00 e01, integral_add_measure e10 e11,
    integral_smul_measure, integral_dirac, smul_eq_mul, X_pair, hX'0, hX'1,
    Matrix.cons_val_zero, hw0_toReal, hw1_toReal,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  norm_num

private theorem hX1mean : (∫ ω, X ω 1 ∂selectedMeasure μ X w) = 9 / 4 := by
  have e00 := integrable_piece (fun ω : Fin 2 × Fin 2 => (w (X ω)).toReal * X ω 1) (0, 0)
  have e01 := integrable_piece (fun ω : Fin 2 × Fin 2 => (w (X ω)).toReal * X ω 1) (0, 1)
  have e10 := integrable_piece (fun ω : Fin 2 × Fin 2 => (w (X ω)).toReal * X ω 1) (1, 0)
  have e11 := integrable_piece (fun ω : Fin 2 × Fin 2 => (w (X ω)).toReal * X ω 1) (1, 1)
  rw [show selectedMeasure μ X w = μ.withDensity (fun ω => w (X ω)) from rfl,
    integral_withDensity_eq_integral_toReal_smul hfm hw_lt_top]
  simp only [hμ_expand, integral_add_measure (e00.add_measure e01) (e10.add_measure e11),
    integral_add_measure e00 e01, integral_add_measure e10 e11,
    integral_smul_measure, integral_dirac, smul_eq_mul, X_pair, hX'0, hX'1,
    Matrix.cons_val_zero, Matrix.cons_val_one, hw0_toReal, hw1_toReal,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  norm_num

-- Selected response mean on a non-degenerate two-bit instance: both regressor
-- coordinates and the residual are non-constant, selection is nontrivial, and both
-- regression coefficients are nonzero, giving `5 + (7 * (7 / 4) + 11 * (9 / 4)) = 42`.
example : (∫ ω, response a B X E ω 0 ∂selectedMeasure μ X w) = 42 := by
  have hμprob : IsProbabilityMeasure μ := by
    show IsProbabilityMeasure (μ₀.prod μ₀)
    infer_instance
  have hEint : ∀ j : Fin 1, Integrable (fun ω => E ω j) μ := by
    intro j
    fin_cases j
    exact hEint0
  have hEzero : ∀ j : Fin 1, (∫ ω, E ω j ∂μ) = 0 := by
    intro j
    fin_cases j
    exact hEzero0
  have hXint : ∀ k : Fin 2, Integrable (fun ω => X ω k) (selectedMeasure μ X w) := by
    intro k
    fin_cases k
    · exact hXint0
    · exact hXint1
  have hmain := integral_response_selected_eq μ a B X E w hX hE hind hEint hEzero hw hnorm hXint
  have h0 := hmain 0
  simp only [Fin.sum_univ_two, ha0, hB00, hB01, hX0mean, hX1mean] at h0
  norm_num at h0
  exact h0

end DomainsTest.Biology.StatisticalGenetics.SelectedMeans
