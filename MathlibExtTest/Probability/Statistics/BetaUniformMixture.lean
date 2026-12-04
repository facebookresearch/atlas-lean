/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.BetaUniformMixture
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the beta-uniform mixture of p-values and its score

The tests use the asymmetric parameters `lam = 1/4`, `a = 1/2`, where `(1/9)^(a - 1) = 3`:

* `bumDensity (1/4) (1/2) (1/9) = 1/4 + (3/4)(1/2)·3 = 11/8`, which changes to `9/8` when the
  weights of the two components are swapped, and `bumDensity (1/4) (1/2) 1 = 5/8`;
* `bumLogLik (1/4) (1/2) (1/9, 1) = log (11/8) + log (5/8) < 0`;
* `IsBUMMLE (1) 1 (1/2)` holds (a single P-value `1` is fitted best by the pure noise model), while
  `IsBUMMLE (1/9) 1 (1/2)` fails because `(1/4, 1/2)` has log-likelihood `log (11/8) > 0`, and
  `IsBUMMLE (1) 1 1` fails because the shape parameter must lie in `(0, 1)`;
* the two-groups model `bumModel (1/4) (1/2)` has null density `1` and non-null density
  `(1/2)·3 = 3/2` at `1/9`, null density `0` at `2`, and local false discovery rate
  `(1/4) / (11/8) = 2/11` at `1/9`;
* `bumScore (1/2) (1/4) (1/16) = log 2 > 0` (`x < τ`) and `bumScore (1/2) (1/4) 1 = -log 2 < 0`
  (`x > τ`), and exchanging `x` and `τ` changes the sign.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.TwoGroupsTesting
open MathlibExt.Probability.Statistics.BetaUniformMixture

namespace MathlibExtTest.Probability.Statistics.BetaUniformMixture

/-- `(1/9)^(1/2 - 1) = 3`. -/
private theorem ninth_rpow : ((1 : ℝ) / 9) ^ ((1 : ℝ) / 2 - 1) = 3 := by
  rw [show ((1 : ℝ) / 9) = ((1 : ℝ) / 3) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

/-- `log (1/4) = -(2 log 2)`. -/
private theorem log_quarter : Real.log (1 / 4) = -(2 * Real.log 2) := by
  rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- `log (1/16) = -(4 log 2)`. -/
private theorem log_sixteenth : Real.log (1 / 16) = -(4 * Real.log 2) := by
  rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  push_cast
  ring

/-- **Mixture density at `1/9`.** `f(1/9 | 1/4, 1/2) = 1/4 + (3/4)(1/2)·3 = 11/8`. -/
example : bumDensity (1 / 4) (1 / 2) (1 / 9) = 11 / 8 := by
  rw [bumDensity, ninth_rpow]
  norm_num

/-- **The weight multiplies the noise component.** Swapping the weights of the two components
gives `f(1/9 | 3/4, 1/2) = 3/4 + (1/4)(1/2)·3 = 9/8`, not `11/8`. -/
example : bumDensity (1 / 4) (1 / 2) (1 / 9) ≠ bumDensity (3 / 4) (1 / 2) (1 / 9) := by
  rw [bumDensity, bumDensity, ninth_rpow]
  norm_num

/-- **Mixture density at `1`.** `f(1 | 1/4, 1/2) = 1/4 + (3/4)(1/2) = 5/8`. -/
example : bumDensity (1 / 4) (1 / 2) 1 = 5 / 8 := by
  rw [bumDensity, Real.one_rpow]
  norm_num

/-- **Log-likelihood of two P-values.** For the data `(1/9, 1)`,
`bumLogLik (1/4) (1/2) = log (11/8) + log (5/8)`. -/
example : bumLogLik (1 / 4) (1 / 2) ![1 / 9, 1] = Real.log (11 / 8) + Real.log (5 / 8) := by
  rw [bumLogLik, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [bumDensity, bumDensity, ninth_rpow, Real.one_rpow]
  norm_num

/-- **The log-likelihood can be negative.** `log (11/8) + log (5/8) = log (55/64) < 0`. -/
example : bumLogLik (1 / 4) (1 / 2) ![1 / 9, 1] < 0 := by
  rw [bumLogLik, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [bumDensity, bumDensity, ninth_rpow, Real.one_rpow, ← Real.log_mul (by norm_num)
    (by norm_num)]
  exact Real.log_neg (by norm_num) (by norm_num)

/-- **A maximum-likelihood estimate.** For the single P-value `1`, the pure noise parameters
`(1, 1/2)` maximize the log-likelihood: `log (lam' + (1 - lam') a') ≤ 0 = log 1`. -/
example : IsBUMMLE ![(1 : ℝ)] 1 (1 / 2) := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩, fun lam' hlam' a' ha' => ?_⟩
  simp only [bumLogLik, bumDensity, Fin.sum_univ_one, Matrix.cons_val_zero, Real.one_rpow,
    sub_self, zero_mul, add_zero, mul_one, Real.log_one]
  have h1 : 0 ≤ 1 - lam' := sub_nonneg.2 hlam'.2
  refine Real.log_nonpos (by nlinarith [hlam'.1, ha'.1]) ?_
  nlinarith [ha'.2, hlam'.1]

/-- **Not a maximum-likelihood estimate.** For the single P-value `1/9`, the pure noise
parameters `(1, 1/2)` have log-likelihood `0`, smaller than `log (11/8)` at `(1/4, 1/2)`. -/
example : ¬ IsBUMMLE ![(1 : ℝ) / 9] 1 (1 / 2) := by
  rintro ⟨-, -, h⟩
  have h1 := h (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [bumLogLik, Fin.sum_univ_one, Matrix.cons_val_zero] at h1
  rw [bumDensity, bumDensity, ninth_rpow] at h1
  norm_num at h1
  exact absurd h1 (not_le.2 (Real.log_pos (by norm_num)))

/-- **The shape parameter lies in `(0, 1)`.** `(1, 1)` is not a maximum-likelihood estimate,
although it fits the P-value `1` as well as `(1, 1/2)`. -/
example : ¬ IsBUMMLE ![(1 : ℝ)] 1 1 := by
  rintro ⟨-, ⟨-, h⟩, -⟩
  exact lt_irrefl _ h

/-- **The mixture weight is at most `1`.** With the weight `2` and `a = 1/2` the single P-value
`1` has density `2 - 1/2 = 3/2`, larger than at any admissible pair, but `(2, 1/2)` is not a
maximum-likelihood estimate because `lam` must lie in `[0, 1]`. -/
example : ¬ IsBUMMLE ![(1 : ℝ)] 2 (1 / 2) := by
  rintro ⟨⟨-, h⟩, -, -⟩
  norm_num at h

/-- **The mixture weight is nonnegative.** With the weight `-1` and `a = 1/2` the single P-value
`1/9` has density `-1 + 2 · (1/2) · 3 = 2`, but `(-1, 1/2)` is not a maximum-likelihood estimate
because `lam` must lie in `[0, 1]`. -/
example : ¬ IsBUMMLE ![(1 : ℝ) / 9] (-1) (1 / 2) := by
  rintro ⟨⟨h, -⟩, -, -⟩
  norm_num at h

/-- **The shape parameter is positive.** `(1, 0)` gives the single P-value `1` the uniform density
`1`, as `(1, 1/2)` does, but it is not a maximum-likelihood estimate because `a` must lie in
`(0, 1)`. -/
example : ¬ IsBUMMLE ![(1 : ℝ)] 1 0 := by
  rintro ⟨-, ⟨h, -⟩, -⟩
  exact lt_irrefl _ h

/-- **Test mixture model.** The two-groups model `bumModel (1/4) (1/2)`: mixture weight
`lam = 1/4` and shape parameter `a = 1/2`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
beta-uniform mixture with mixture parameter λ and shape parameter a). -/
noncomputable abbrev testModel : TwoGroupsModel :=
  bumModel (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- `B(1, 1) = 1`. -/
private theorem beta_one_one : beta 1 1 = 1 := by
  rw [beta, Real.Gamma_one, show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial]
  norm_num

/-- `B(1/2, 1) = 2`. -/
private theorem beta_half_one : beta (1 / 2) 1 = 2 := by
  have h := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  rw [beta, Real.Gamma_one, Real.Gamma_add_one (by norm_num)]
  field_simp

/-- **Prior null probability.** The prior null probability of `bumModel (1/4) (1/2)` is
`1/4`. -/
example : testModel.π₀ = 1 / 4 := rfl

/-- **Null density.** Unfolding `bumModel`, its null density at `1/9` is the `Beta(1, 1)`
density `1 / B(1, 1) = 1`. -/
example : testModel.f₀ (1 / 9) = 1 := by
  change betaPDFReal 1 1 (1 / 9) = 1
  simp only [betaPDFReal, show (0 : ℝ) < 1 / 9 ∧ (1 : ℝ) / 9 < 1 from ⟨by norm_num, by norm_num⟩,
    beta_one_one, sub_self, Real.rpow_zero]
  norm_num

/-- **The null density vanishes off `(0, 1)`.** `bumModel`'s null density at `2` is `0`. -/
example : testModel.f₀ 2 = 0 := by
  change betaPDFReal 1 1 2 = 0
  simp only [betaPDFReal, show ¬((0 : ℝ) < 2 ∧ (2 : ℝ) < 1) from by norm_num, ↓reduceIte]

/-- **Non-null density.** Unfolding `bumModel`, its non-null density at `1/9` is the
`Beta(1/2, 1)` density `(1 / B(1/2, 1)) (1/9)^(-1/2) = (1/2)·3 = 3/2`. -/
example : testModel.f₁ (1 / 9) = 3 / 2 := by
  change betaPDFReal (1 / 2) 1 (1 / 9) = 3 / 2
  simp only [betaPDFReal, show (0 : ℝ) < 1 / 9 ∧ (1 : ℝ) / 9 < 1 from ⟨by norm_num, by norm_num⟩,
    beta_half_one, ninth_rpow, sub_self, Real.rpow_zero]
  norm_num

/-- **Local false discovery rate.** At `1/9` the local false discovery rate of
`bumModel (1/4) (1/2)` is `(1/4 · 1) / (1/4 · 1 + 3/4 · 3/2) = 2/11`. -/
example : testModel.localFdr (1 / 9) = 2 / 11 := by
  have h0 : betaPDFReal 1 1 (1 / 9) = 1 := by
    simp only [betaPDFReal,
      show (0 : ℝ) < 1 / 9 ∧ (1 : ℝ) / 9 < 1 from ⟨by norm_num, by norm_num⟩,
      beta_one_one, sub_self, Real.rpow_zero]
    norm_num
  have h1 : betaPDFReal (1 / 2) 1 (1 / 9) = 3 / 2 := by
    simp only [betaPDFReal,
      show (0 : ℝ) < 1 / 9 ∧ (1 : ℝ) / 9 < 1 from ⟨by norm_num, by norm_num⟩,
      beta_half_one, ninth_rpow, sub_self, Real.rpow_zero]
    norm_num
  change (1 / 4 : ℝ) * betaPDFReal 1 1 (1 / 9) /
    ((1 / 4) * betaPDFReal 1 1 (1 / 9) + (1 - 1 / 4) * betaPDFReal (1 / 2) 1 (1 / 9)) = 2 / 11
  rw [h0, h1]
  norm_num

/-- **Score of a P-value smaller than the threshold.** `bumScore (1/2) (1/4) (1/16) = log 2`,
since `(-1/2)(log (1/16) - log (1/4)) = log 2`. -/
example : bumScore (1 / 2) (1 / 4) (1 / 16) = Real.log 2 := by
  rw [bumScore, log_quarter, log_sixteenth]
  ring

/-- **Score of a P-value larger than the threshold.** `bumScore (1/2) (1/4) 1 = -log 2 < 0`. -/
example : bumScore (1 / 2) (1 / 4) 1 = -Real.log 2 ∧ bumScore (1 / 2) (1 / 4) 1 < 0 := by
  have h : bumScore (1 / 2) (1 / 4) 1 = -Real.log 2 := by
    rw [bumScore, log_quarter, Real.log_one]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  exact neg_lt_zero.2 (Real.log_pos (by norm_num))

/-- **The score is not symmetric in `x` and `τ`.** Exchanging `x = 1/16` and `τ = 1/4` changes
the score from `log 2` to `-log 2`. -/
example : bumScore (1 / 2) (1 / 16) (1 / 4) = -Real.log 2 := by
  rw [bumScore, log_quarter, log_sixteenth]
  ring

end MathlibExtTest.Probability.Statistics.BetaUniformMixture
