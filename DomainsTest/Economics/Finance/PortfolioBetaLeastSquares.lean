/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.PortfolioBetaLeastSquares
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Tests for beta as the least-squares slope

With two equally likely returns, reversing the asset and market changes the beta. The square
loss can be computed directly, including at the minimizing pair.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Finance.PortfolioBeta
open scoped ENNReal

namespace DomainsTest.Economics.Finance.PortfolioBetaLeastSquares

private noncomputable abbrev law : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

private instance : IsProbabilityMeasure law where
  measure_univ := by
    simp only [law, smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def asset (i : Fin 2) : ℝ := if i = 0 then 5 else 1
private def market (i : Fin 2) : ℝ := if i = 0 then 1 else 3

private theorem integral_uniform (f : Fin 2 → ℝ) : law[f] = (f 0 + f 1) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem memLp_uniform (f : Fin 2 → ℝ) : MemLp f 2 law := MemLp.of_discrete

private theorem mean_asset : law[asset] = 3 := by
  rw [integral_uniform]
  norm_num [asset]

private theorem mean_market : law[market] = 2 := by
  rw [integral_uniform]
  norm_num [market]

private theorem variance_asset : Var[asset; law] = 4 := by
  rw [variance_eq_sub (memLp_uniform asset), mean_asset, integral_uniform]
  norm_num [asset]

private theorem variance_market : Var[market; law] = 1 := by
  rw [variance_eq_sub (memLp_uniform market), mean_market, integral_uniform]
  norm_num [market]

private theorem covariance_asset_market : cov[asset, market; law] = -2 := by
  rw [covariance_eq_sub (memLp_uniform asset) (memLp_uniform market), mean_asset, mean_market,
    integral_uniform]
  norm_num [Pi.mul_apply, asset, market]

private theorem beta_asset_market : assetBeta law asset market = -2 := by
  rw [assetBeta, covariance_asset_market, variance_market, div_one]

example : assetBeta law asset market = -2 ∧ assetBeta law market asset = -1 / 2 := by
  refine ⟨beta_asset_market, ?_⟩
  rw [assetBeta, covariance_comm (X := market) (Y := asset), covariance_asset_market, variance_asset]
  norm_num

private noncomputable def loss (a b : ℝ) : ℝ := ∫ i, (asset i - a - b * market i) ^ 2 ∂law

-- Direct integration gives an exact fit at `(7, -2)`, and both coefficients are forced.
private theorem loss_eq (a b : ℝ) : loss a b = (3 - a - 2 * b) ^ 2 + (b + 2) ^ 2 := by
  rw [loss, integral_uniform]
  norm_num [asset, market]
  ring

example (a b : ℝ) : loss a b = 0 ↔ b = -2 ∧ a = 7 := by
  rw [loss_eq]
  constructor
  · intro h
    have hb : b = -2 := by
      by_contra hne
      have hp : 0 < (b + 2) ^ 2 := sq_pos_of_ne_zero (by intro hz; apply hne; linarith)
      linarith only [h, hp, sq_nonneg (3 - a - 2 * b)]
    refine ⟨hb, ?_⟩
    rw [hb] at h
    by_contra hne
    have hp : 0 < (3 - a - 2 * (-2)) ^ 2 :=
      sq_pos_of_ne_zero (by intro hz; apply hne; linarith)
    linarith only [h, hp, sq_nonneg ((-2 : ℝ) + 2)]
  · rintro ⟨rfl, rfl⟩
    norm_num

-- Client: the finance specialization produces the coefficients for these returns.
example : IsMinOn (fun p : ℝ × ℝ ↦ loss p.1 p.2) Set.univ (7, -2) := by
  unfold loss
  rw [isMinOn_least_squares_iff_assetBeta (memLp_uniform asset) (memLp_uniform market)
    (by rw [variance_market]; norm_num), beta_asset_market, mean_asset, mean_market]
  norm_num

end DomainsTest.Economics.Finance.PortfolioBetaLeastSquares
