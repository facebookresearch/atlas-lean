/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.MoranEffect
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.NormNum

/-! # Tests for the Moran effect

Worked values of `correlation` under the uniform probability measure on four points, for
`X = (1, 1, -1, -1)`, `Y = (1, -1, 1, -1)` and `Z = X + Y = (2, 0, 0, -2)`: `X` and `Y` are
uncorrelated, `X` and `Z` have correlation `1 / √2`, `X` and `-X` have correlation `-1`, and a
constant has correlation `0` with anything. Then a use of `moran_effect`: the populations'
correlation is the noise correlation `c₁₂ / (σ₁ σ₂)`.
-/

namespace DomainsTest.Biology.Ecology.MoranEffect

open MeasureTheory ProbabilityTheory WantedExt.Biology.Ecology.MoranEffectWanted

/-- The uniform probability measure on four points. -/
private noncomputable def μ4 : Measure (Fin 4) := (4⁻¹ : ENNReal) • Measure.count

private instance : IsProbabilityMeasure μ4 :=
  ⟨by
    simp only [μ4, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

private def X4 : Fin 4 → ℝ := ![1, 1, -1, -1]

private def Y4 : Fin 4 → ℝ := ![1, -1, 1, -1]

private def Z4 : Fin 4 → ℝ := ![2, 0, 0, -2]

private theorem aemeasurable4 (f : Fin 4 → ℝ) : AEMeasurable f μ4 :=
  (measurable_of_countable f).aemeasurable

private theorem cov_X4_X4 : cov[X4, X4; μ4] = 1 := by
  simp [covariance, μ4, integral_smul_measure, integral_fintype, Fin.sum_univ_four, X4]
  norm_num

private theorem cov_Y4_Y4 : cov[Y4, Y4; μ4] = 1 := by
  simp [covariance, μ4, integral_smul_measure, integral_fintype, Fin.sum_univ_four, Y4]
  norm_num

private theorem cov_Z4_Z4 : cov[Z4, Z4; μ4] = 2 := by
  simp [covariance, μ4, integral_smul_measure, integral_fintype, Fin.sum_univ_four, Z4]
  norm_num

private theorem cov_X4_Y4 : cov[X4, Y4; μ4] = 0 := by
  simp [covariance, μ4, integral_smul_measure, integral_fintype, Fin.sum_univ_four, X4, Y4]

private theorem cov_X4_Z4 : cov[X4, Z4; μ4] = 1 := by
  simp [covariance, μ4, integral_smul_measure, integral_fintype, Fin.sum_univ_four, X4, Z4]
  norm_num

/-- `X` and `Y` are uncorrelated. -/
example : correlation X4 Y4 μ4 = 0 := by
  rw [correlation, cov_X4_Y4, zero_div]

/-- `X` and `Z = X + Y` have correlation `1 / √(1 · 2) = 1 / √2`. -/
example : correlation X4 Z4 μ4 = 1 / Real.sqrt 2 := by
  rw [correlation, cov_X4_Z4, ← covariance_self (aemeasurable4 X4),
    ← covariance_self (aemeasurable4 Z4), cov_X4_X4, cov_Z4_Z4, one_mul]

/-- `X` and `-X` have correlation `-1`. -/
example : correlation X4 (fun ω => -X4 ω) μ4 = -1 := by
  rw [correlation, covariance_fun_neg_right, variance_fun_neg,
    ← covariance_self (aemeasurable4 X4), cov_X4_X4]
  norm_num

/-- A constant has correlation `0` with anything. -/
example : correlation X4 (fun _ => 3) μ4 = 0 := by
  rw [correlation, covariance_const_right, zero_div]

/-- In the stationary regime of the Moran model, the populations' correlation is the noise
correlation `c₁₂ / (σ₁ σ₂)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x ε : Fin 2 → ℤ → Ω → ℝ) (a : ℝ) (σ : Fin 2 → ℝ) (c₁₂ : ℝ)
    (ha : |a| < 1) (hσ : ∀ n, 0 < σ n)
    (hx_meas : ∀ n t, Measurable (x n t)) (hε_meas : ∀ n t, Measurable (ε n t))
    (hx_mem : ∀ n t, MemLp (x n t) 2 μ) (hε_mem : ∀ n t, MemLp (ε n t) 2 μ)
    (h_dyn : ∀ n t ω, x n (t + 1) ω = a * x n t ω + ε n t ω)
    (hε_mean : ∀ n t, μ[ε n t] = 0) (hε_var : ∀ n t, Var[ε n t; μ] = σ n ^ 2)
    (hε_cov : ∀ t, cov[ε 0 t, ε 1 t; μ] = c₁₂)
    (h_indep : iIndepFun (fun t : ℤ => fun ω n => ε n t ω) μ)
    (h_ident : ∀ s t, IdentDistrib (fun ω n => ε n s ω) (fun ω n => ε n t ω) μ μ)
    (hx_mean : ∀ n t, μ[x n t] = 0)
    (hx_stat_var : ∀ n s t, Var[x n s; μ] = Var[x n t; μ])
    (hx_stat_cov : ∀ s t, cov[x 0 s, x 1 s; μ] = cov[x 0 t, x 1 t; μ]) (t : ℤ) :
    correlation (x 0 t) (x 1 t) μ = c₁₂ / (σ 0 * σ 1) := by
  rw [(moran_effect μ x ε a σ c₁₂ ha hσ hx_meas hε_meas hx_mem hε_mem h_dyn hε_mean hε_var
    hε_cov h_indep h_ident hx_mean hx_stat_var hx_stat_cov).2.2.1 t, correlation, hε_cov t,
    hε_var 0 t, hε_var 1 t, ← mul_pow, Real.sqrt_sq (mul_pos (hσ 0) (hσ 1)).le]

end DomainsTest.Biology.Ecology.MoranEffect
