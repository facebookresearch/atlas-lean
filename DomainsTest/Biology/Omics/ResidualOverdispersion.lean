/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ResidualOverdispersion

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open Domains.Biology.Omics.ResidualOverdispersion
open Domains.Biology.Omics.NBGammaOverdispersion (countKernel)
open MathlibExt.Biology.Omics.HierarchicalCount (poissonExposureLik)

namespace DomainsTest.Biology.Omics.ResidualOverdispersion

/-! ### Noise laws: rates, not scales -/

-- `θ = 1/2`, `s = 3`: shape `2` and rate `1/(s θ) = 2/3`, not the scale `3/2`.
example : technicalNoiseLaw (1 / 2) 3 = gammaMeasure 2 (2 / 3) := by
  norm_num [technicalNoiseLaw]

example : (∫ x, x ∂technicalNoiseLaw (1 / 2) 3) = 3 ∧
    variance id (technicalNoiseLaw (1 / 2) 3) = 9 / 2 := by
  refine ⟨integral_id_technicalNoiseLaw (by norm_num) (by norm_num), ?_⟩
  rw [variance_technicalNoiseLaw (by norm_num) (by norm_num)]
  norm_num

-- `δ = 1/4`: the biological effect has mean `1` and variance `1/4`, not `4`.
example : biologicalNoiseLaw (1 / 4) = gammaMeasure 4 4 := by
  norm_num [biologicalNoiseLaw]

example : (∫ x, x ∂biologicalNoiseLaw (1 / 4)) = 1 ∧
    variance id (biologicalNoiseLaw (1 / 4)) = 1 / 4 :=
  ⟨integral_id_biologicalNoiseLaw (by norm_num), variance_biologicalNoiseLaw (by norm_num)⟩

example : IsProbabilityMeasure (biologicalNoiseLaw 2) :=
  isProbabilityMeasure_biologicalNoiseLaw (by norm_num)

/-! ### The integrated likelihood -/

theorem nb_zero : negBinomialReal 1 1 0 = 1 / 2 := by
  norm_num [negBinomialReal]

theorem nb_one : negBinomialReal 1 1 1 = 1 / 4 := by
  norm_num [negBinomialReal]

-- `δ = 1`, `c = 1`: integrating `Poisson(ρ)` over `Gamma(1, 1)` gives `1/2` at `0`, `1/4` at `1`.
example : ∫ ρ, poissonExposureLik 1 0 ρ ∂biologicalNoiseLaw 1 = 1 / 2 := by
  rw [integral_biologicalNoiseLaw_poissonExposureLik one_pos zero_le_one, inv_one, nb_zero]

example : ∫ ρ, poissonExposureLik 1 1 ρ ∂biologicalNoiseLaw 1 = 1 / 4 := by
  rw [integral_biologicalNoiseLaw_poissonExposureLik one_pos zero_le_one, inv_one, nb_one]

-- The count law given the technical effect is that integral: `φ = μ = w = 1`, `δ = 1`.
example : (countKernel (1 * 1) 1⁻¹ 1).real {0} = 1 / 2 := by
  rw [countKernel_real_singleton_eq_integral zero_le_one zero_le_one zero_le_one one_pos,
    mul_one, mul_one, integral_biologicalNoiseLaw_poissonExposureLik one_pos zero_le_one,
    inv_one, nb_zero]

-- The gamma-function form at `k = 0`: `(1 / (m + 1))¹ = 1/2` for `m = 1`.
example : (countKernel (1 * 1) 1⁻¹ 1).real {0} = 1 / 2 := by
  rw [countKernel_real_singleton_eq_gamma zero_le_one zero_le_one zero_le_one one_pos]
  norm_num

-- `φ = 2`, `μ = 3`, `w = 1`, `δ = 1/2`: mean `6`, variance `6 + 36/2 = 24`.
example : (∫ k : ℕ, (k : ℝ) ∂countKernel (2 * 3) (1 / 2)⁻¹ 1) = 6 ∧
    variance (fun k : ℕ => (k : ℝ)) (countKernel (2 * 3) (1 / 2)⁻¹ 1) =
      24 := by
  have h := mean_variance_countKernel (φ := 2) (μ := 3) (w := 1) (δ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

-- Reading `δ` as the negative binomial size would give `6 + 36 · 2 = 78` instead.
example : variance (fun k : ℕ => (k : ℝ))
    (countKernel (2 * 3) (1 / 2)⁻¹ 1) ≠ 78 := by
  rw [(mean_variance_countKernel (φ := 2) (μ := 3) (w := 1) (δ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2]
  norm_num

/-! ### Trend and residual -/

example : grbf 0 1 0 = 1 := by simp [grbf]

example : grbf 1 2 3 = exp (-(1 / 2)) := by norm_num [grbf]

-- Zero width: division by zero gives `0`, so the basis function is constantly `1`.
example : grbf 0 0 5 = 1 := by simp [grbf]

example : grbf 0 1 2 ≠ 1 := by
  rw [Ne, grbf_eq_one_iff one_ne_zero]
  norm_num

-- One basis function: `f(1) = 1 - 1 · 0 + 2 · exp 0 = 3`.
example : trend 1 (-1) ![2] ![0] ![1] 1 = 3 := by
  norm_num [trend, grbf]

-- At `μ = e²`: `f = 1 - 2 + 2 exp(-2)`.
example : trend 1 (-1) ![2] ![0] ![1] (exp 2) = 1 - 2 + 2 * exp (-2) := by
  norm_num [trend, grbf]

example (μ : ℝ) : trend 1 2 ![] ![] ![] μ = 1 + 2 * log μ := trend_zero_basis 1 2 _ _ _ μ

example : residualOverdispersion (fun _ => 1) 5 (exp 3) = 2 := by
  rw [show (3 : ℝ) = 1 + 2 by norm_num, residualOverdispersion_exp_add]

example : 0 < residualOverdispersion (fun _ => 1) 5 (exp 3) :=
  (residualOverdispersion_pos_iff _ _ (exp_pos 3)).2 (exp_lt_exp.2 (by norm_num))

example : residualOverdispersion (fun _ => 1) 5 1 < 0 :=
  (residualOverdispersion_neg_iff _ _ one_pos).2 (by simp)

/-! ### Priors -/

example : IsProbabilityMeasure (residualPrior 5 4) :=
  isProbabilityMeasure_residualPrior (by norm_num) 4

-- Unit scale: `t_η(0, 1)` is Student's law itself.
example : residualPrior 5 1 = studentTMeasure 5 := by
  simp [residualPrior, Measure.map_id']

-- Zero scale: `t_η(0, 0)` is the point mass at `0`.
example : residualPrior 5 0 = Measure.dirac 0 := by
  have := isProbabilityMeasure_studentTMeasure (k := 5) (by norm_num)
  simp [residualPrior, Measure.map_const]

-- No degrees of freedom: the zero measure, not a probability law.
example (σsq : ℝ≥0) : residualPrior 0 σsq = 0 := by
  simp [residualPrior, studentTMeasure]

def f₀ : ℝ → ℝ := trend 1 (-1) ![2] ![0] ![1]

theorem hf₀ : Measurable f₀ := measurable_trend _ _ _ _ _

example : IsProbabilityMeasure (jointPrior f₀ 1 5 4) :=
  isProbabilityMeasure_jointPrior f₀ 1 (by norm_num) 4

example : IndepFun Prod.fst (fun q : ℝ × ℝ => residualOverdispersion f₀ q.1 q.2)
      (jointPrior f₀ 1 5 4) ∧
    (jointPrior f₀ 1 5 4).map (fun q => residualOverdispersion f₀ q.1 q.2) = residualPrior 5 4 := by
  obtain ⟨h1, -, h3⟩ := indepFun_residualOverdispersion_jointPrior hf₀ 1 (η := 5) (by norm_num) 4
  exact ⟨h1, h3⟩

example : jointPrior f₀ 1 5 4 = logNormalMeasure 0 1 ⊗ₘ logTKernel f₀ 5 4 :=
  jointPrior_eq_compProd hf₀ 1 5 4

example : logTKernel f₀ 5 4 1 = (residualPrior 5 4).map fun e => exp (3 + e) := by
  rw [logTKernel_apply hf₀, show f₀ 1 = 3 by norm_num [f₀, trend, grbf]]

example : ∀ᵐ q ∂jointPrior f₀ 1 5 4, 0 < q.1 ∧ 0 < q.2 := ae_pos_jointPrior hf₀ 1 5 4

example : (gammaMeasure ((5 : ℕ) / 2) ((5 : ℕ) / 2)).bind
    (fun w => gaussianReal 0 (4 / w.toNNReal)) = residualPrior 5 4 :=
  bind_gaussianReal_gammaMeasure_eq_residualPrior (by norm_num) 4

-- `η = 1`, `σ² = 1`, `e = 1`: the precision given the residual is `Gamma(1, 1)`.
example (w : ℝ) (hw : 0 < w) :
    gaussianPDFReal 0 (1 / w.toNNReal) 1 * gammaPDFReal ((1 : ℕ) / 2) ((1 : ℕ) / 2) w =
      Real.Gamma (((1 : ℕ) + 1) / 2) / (√((1 : ℕ) * π * (1 : ℝ≥0)) * Real.Gamma ((1 : ℕ) / 2)) *
          (1 + 1 ^ 2 / ((1 : ℕ) * (1 : ℝ≥0))) ^ (-(((1 : ℕ) + 1) / 2 : ℝ)) *
        gammaPDFReal 1 1 w := by
  rw [gaussianPDFReal_mul_gammaPDFReal (by norm_num) one_pos 1 hw]
  norm_num

example : IsProbabilityMeasure (trendHyperprior 2 2 (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (isProbabilityMeasure_trendHyperprior (by norm_num) (by norm_num) _ _).1

example : ∀ᵐ x ∂varianceHyperprior 2 2, 0 < x := ae_pos_varianceHyperprior 2 2

-- `σ² = 3`, `V_β = I`: each coefficient has variance `3`, and distinct ones are uncorrelated.
example : cov[fun x => x 0, fun x => x 0;
      coefficientKernel (0 : EuclideanSpace ℝ (Fin 2)) 1 3] = 3 ∧
    cov[fun x => x 0, fun x => x 1; coefficientKernel (0 : EuclideanSpace ℝ (Fin 2)) 1 3] = 0 := by
  have h := (integral_covariance_coefficientKernel (0 : EuclideanSpace ℝ (Fin 2))
    Matrix.PosSemidef.one (by norm_num : (0 : ℝ) ≤ 3)).2
  exact ⟨by simpa using h 0 0, by simpa using h 0 1⟩

/-! ### Decomposition -/

-- All of `log₂(4/1) = 2` is mean contribution when `f_A = log`, `μ_A = δ_A = 4`, `δ_B = μ_B = 1`.
example : residualOverdispersion log 4 4 = 0 ∧ residualOverdispersion (fun _ => 0) 1 1 = 0 ∧
    logb 2 (4 / 1) = 2 := by
  refine ⟨by simp [residualOverdispersion], by simp [residualOverdispersion], ?_⟩
  rw [div_one, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]

example : logb 2 (4 / 1) = logb 2 (exp 1) * ((log 4 - 0) +
    (residualOverdispersion log 4 4 - residualOverdispersion (fun _ => 0) 1 1)) :=
  logb_div_eq_mean_add_residual log (fun _ => 0) 4 1 (by norm_num) (by norm_num)

example : logb 2 (exp 3 / exp 1) = logb 2 (exp 1) *
    (residualOverdispersion (fun _ => 0) 7 (exp 3) -
      residualOverdispersion (fun _ => 0) 9 (exp 1)) :=
  logb_div_eq_residual_change _ _ (exp_pos 3) (exp_pos 1) rfl

/-! ### Posterior summaries -/

def up : Measure (ℝ × ℝ) := Measure.dirac (1, 0)

def split : Measure (ℝ × ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1, 0) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0, 1)

def tie : Measure (ℝ × ℝ) := Measure.dirac (0, 0)

example : tailProb up (1 / 2) = 1 ∧ tailProb up 2 = 0 ∧ upProb up = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [tailProb, upProb, up, Measure.real, Measure.dirac_apply]

example : signStatistic up = 1 := by
  norm_num [signStatistic, upProb, up, Measure.real, Measure.dirac_apply]

-- A symmetric posterior: the tail probability at `1/2` is `1`, the sign statistic `0`.
theorem split_tail : tailProb split (1 / 2) = 1 := by
  norm_num [tailProb, split, Measure.real, Measure.dirac_apply, ENNReal.inv_two_add_inv_two]

theorem split_up : upProb split = 1 / 2 := by
  norm_num [upProb, split, Measure.real, Measure.dirac_apply]

example : signStatistic split = 0 := by
  rw [signStatistic, split_up]
  norm_num

example : tailProb split (1 / 2) = upProb split + upProb split := by
  rw [split_tail, split_up]
  norm_num

-- A posterior with an atom on the tie: the zero-tolerance tail probability is `0`, not `1`.
example : tailProb tie 0 = 0 ∧ tie {p | p.1 = p.2} = 1 := by
  refine ⟨?_, ?_⟩ <;> norm_num [tailProb, tie, Measure.real, Measure.dirac_apply]

example (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q] (hQ : Q ≪ volume) : tailProb Q 0 = 1 :=
  tailProb_zero_eq_one Q (measure_ties_eq_zero Q hQ)

example : (9 : ℝ) / 10 < signStatistic up ↔ (1 + 9 / 10) / 2 < upProb up ∨
    upProb up < (1 - 9 / 10) / 2 := lt_signStatistic_iff up _

example : tailProb (Measure.dirac ((1 : ℝ), (0 : ℝ))) 1 ≤
    tailProb (Measure.dirac ((1 : ℝ), (0 : ℝ))) (1 / 2) :=
  tailProb_antitone _ (by norm_num)

end DomainsTest.Biology.Omics.ResidualOverdispersion
