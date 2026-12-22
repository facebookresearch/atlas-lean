/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.RareVariantInference.MomentRatioGamma
import Mathlib.Tactic

/-! # A noncentral rank-one quadratic form with nondiagonal covariance -/

open MeasureTheory ProbabilityTheory Matrix Real WithLp
open scoped MatrixOrder RealInnerProductSpace
open WantedExt.Biology.MomentRatioGammaWanted

namespace DomainsTest.Biology.StatisticalGenetics.MomentRatioGamma

private abbrev N := Fin 2
private noncomputable abbrev μ : EuclideanSpace ℝ N := toLp 2 ![1, 7]
private def A : Matrix N N ℝ := diagonal ![1, 0]
private def R : Matrix (Fin 1) N ℝ := fun _ _ => 1
private noncomputable def V : Matrix N N ℝ := 1 + Rᴴ * R
private noncomputable abbrev P := multivariateGaussian μ V
private noncomputable abbrev Q (x : EuclideanSpace ℝ N) := ofLp x ⬝ᵥ (A *ᵥ ofLp x)

private lemma hp : V.PosDef := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self R)
private lemma ha : A.PosSemidef :=
  posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
private lemma hn : A ≠ 0 := by intro h; have := congrFun (congrFun h 0) 0; norm_num [A] at this
private lemma v_val : V = !![2, 1; 1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [V, R, Matrix.mul_apply, Matrix.one_apply]

example : A * V ≠ V * A := by
  intro h; have eq := congrFun (congrFun h 0) 1
  norm_num [v_val, A, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] at eq

private lemma exact_cumulants : cumulant Q P 1 = 3 ∧ cumulant Q P 2 = 16 ∧
    cumulant Q P 3 = 160 ∧ cumulant Q P 4 = 2304 := by
  obtain ⟨_, _, _, ⟨b, l, _, _, _, _, _, _, H⟩, _⟩ := moment_ratio_gamma μ V A hp ha hn
  have h (k : ℕ) (hk : 1 ≤ k) := H k hk
  change ∀ k : ℕ, 1 ≤ k → cumulant Q P k = _ at h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals rw [h _ (by decide)]
  all_goals norm_num [v_val, A, Matrix.trace, Matrix.diag, pow_succ, Matrix.mul_apply,
    diagonal_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, μ]

-- The MR fit has fractional shape and a negative translation. Its four input cumulants
-- are obtained using A V even though A V is not symmetric and does not equal V A.
example : ∃ α a b : ℝ, α = 25 / 36 ∧ a = 24 / 5 ∧ b = -(1 / 3) ∧
    ∀ q, (gammaMeasure α 1).real {y | q < a * y + b} =
      1 - cdf (gammaMeasure α 1) ((5 / 24) * (q - 3) + 25 / 36) := by
  obtain ⟨_, _, _, _, mean, var, skew, kurt, _, _, _, _, _, _,
    ⟨α, a, b, _, _, _, shape, _, scale, shift, _, _, _, _, tail⟩, _⟩ :=
    moment_ratio_gamma μ V A hp ha hn
  obtain ⟨h1, h2, h3, h4⟩ := exact_cumulants
  change (∫ x, Q x ∂P) = cumulant Q P 1 at mean
  change variance Q P = cumulant Q P 2 at var
  change skewness Q P = cumulant Q P 3 / (cumulant Q P 2) ^ (3 / 2 : ℝ) at skew
  change kurtosis Q P = cumulant Q P 4 / (cumulant Q P 2) ^ 2 + 3 at kurt
  rw [h1] at mean; rw [h2] at var; rw [h3, h2] at skew; rw [h4, h2] at kurt
  have root : √(16 : ℝ) = 4 := by norm_num
  have H : (16 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 * (3 : ℕ) by norm_num, rpow_mul (by norm_num), ←sqrt_eq_rpow,
      root, rpow_natCast]; norm_num
  rw [H] at skew
  change α = 9 * (skewness Q P) ^ 2 / (kurtosis Q P - 3) ^ 2 at shape
  rw [skew, kurt] at shape; norm_num at shape
  have sq : √α = 5 / 6 := (sqrt_eq_iff_mul_self_eq (by rw [shape]; norm_num) (by norm_num)).mpr
    (by rw [shape]; norm_num)
  change a = √(variance Q P) / √α at scale
  change b = (∫ x, Q x ∂P) - a * α at shift
  rw [var, root, sq] at scale; rw [mean, scale, shape] at shift
  refine ⟨α, a, b, shape, by rw [scale]; norm_num, by rw [shift]; norm_num, fun q => ?_⟩
  have eq := tail q
  change _ = 1 - cdf (gammaMeasure α 1) (√α/√(variance Q P) * (q - (∫ x, Q x ∂P)) + α) at eq
  rw [sq, var, root, mean] at eq
  rw [show (5 / 6 / 4 : ℝ) = 5 / 24 by norm_num, shape] at eq
  rwa [shape]

-- Matching the moment ratio and minimizing the squared skewness / kurtosis error really
-- select different shapes for this law.
example : ¬ ∀ β : ℝ, 0 < β →
    (2 / √(25 / 36) - 5 / 2) ^ 2 + (3 + 6 / (25 / 36) - 12) ^ 2 ≤
      (2 / √β - 5 / 2) ^ 2 + (3 + 6 / β - 12) ^ 2 := by
  have H := moment_ratio_gamma μ V A hp ha hn
  obtain ⟨_, _, _, _, _, _, skew, kurt, _, _, _, _, _, _, _, _, optimal⟩ := H
  obtain ⟨_, h2, h3, h4⟩ := exact_cumulants
  change skewness Q P = cumulant Q P 3 / (cumulant Q P 2) ^ (3 / 2 : ℝ) at skew
  change kurtosis Q P = cumulant Q P 4 / (cumulant Q P 2) ^ 2 + 3 at kurt
  rw [h2, h3] at skew; rw [h2, h4] at kurt
  have pw (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = (√x) ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]; norm_num
  rw [pw 16 (by norm_num)] at skew
  norm_num at skew kurt
  have eq := optimal (25 / 36) (by norm_num)
  change ((∀ z : ℝ, 0 < z → _ ≤ _) ↔
    skewness Q P * _ - 2 * (10 - 3 * kurtosis Q P) * _ - 36 = 0) at eq
  simp_rw [show (fun x : EuclideanSpace ℝ N => x.ofLp ⬝ᵥ A *ᵥ x.ofLp) = Q by rfl] at eq
  rw [skew, kurt] at eq
  intro h
  have z := eq.mp h
  have sq : √(25 / 36 : ℝ) = 5 / 6 :=
    (sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [pw _ (by norm_num), sq] at z
  norm_num at z

end DomainsTest.Biology.StatisticalGenetics.MomentRatioGamma
