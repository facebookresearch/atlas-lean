/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.GenoBoost
import MathlibExt.Probability.Statistics.GLM.IRLS
import Mathlib.Tactic.NormNum

/-! # Regression checks for the logistic boosting step

At log-odds `0` the working responses are `2` and `-2` and the weight is `1/4`. For the class
sums `W = (1, 2, 3)` and `U = (1, 1, 1)`, the additive intercept and slope are `9/10` and
`-3/10`. Three individuals of unit weight with genotypes `0, 1, 2` and responses `0, 1, 2` have
the class sums `W = (1, 1, 1)` and `U = (0, 1, 2)`, and the additive fit `c = 0`, `α = 1`; for
`W = (1, 1, 1)` and `U = (0, 1, 0)` the additive fit is `c = 1/3`, `α = 0`. For such individuals,
both minimizer theorems apply. For one individual with genotype `1`,
`W₀ W₁ + W₁ W₂ + 4 W₀ W₂ = 0`, and the additive formulas, read with `x / 0 = 0`, give a score with
a larger loss than another additive score. The first clause of `genoBoost_step` gives the working
response of a case at log-odds `0`. With the labels `y* = (1 + y) / 2`, the mean `σ` and the
weight `workingWeight`, the working response of iteratively reweighted least squares in
`MathlibExt.Probability.Statistics.GLM.IRLS` exceeds `workingResponse` by the log-odds. The
boosting update adds the scaled score. -/

namespace DomainsTest.Biology.StatisticalGenetics.GenoBoost

open Domains.Biology.StatisticalGenetics.GenoBoost Real

/-- At log-odds `0`, a case has working response `2`. -/
example : workingResponse 1 0 = 2 := by
  norm_num [workingResponse, sigmoid_zero]

/-- At log-odds `0`, a control has working response `-2`. -/
example : workingResponse (-1) 0 = -2 := by
  norm_num [workingResponse, sigmoid_zero]

/-- At log-odds `0`, the weight is `1/4`. -/
example : workingWeight 0 = 1 / 4 := by
  norm_num [workingWeight, sigmoid_zero]

/-- For `W = (1, 2, 3)` and `U = (1, 1, 1)`, the additive intercept is `9/10`. -/
example : additiveIntercept ![1, 2, 3] ![1, 1, 1] = 9 / 10 := by
  norm_num [additiveIntercept]

/-- For `W = (1, 2, 3)` and `U = (1, 1, 1)`, the additive slope is `-3/10`. -/
example : additiveSlope ![1, 2, 3] ![1, 1, 1] = -3 / 10 := by
  norm_num [additiveSlope]

/-- Unit weights, genotypes `0, 1, 2` and responses `0, 1, 2` give the class sums
`W = (1, 1, 1)` and `U = (0, 1, 2)`. -/
example : classWeight (fun _ : Fin 3 => (1 : ℝ)) id = ![1, 1, 1] ∧
    classResponse (fun _ : Fin 3 => (1 : ℝ)) (fun i => (i : ℕ)) id = ![0, 1, 2] := by
  constructor <;> funext k <;> fin_cases k <;>
    simp [classWeight, classResponse, Finset.filter_eq']

/-- With those class sums, the additive fit is `c = 0`, `α = 1`. -/
example :
    additiveIntercept ![1, 1, 1] ![0, 1, 2] = 0 ∧ additiveSlope ![1, 1, 1] ![0, 1, 2] = 1 := by
  constructor <;> norm_num [additiveIntercept, additiveSlope]

/-- For `W = (1, 1, 1)` and `U = (0, 1, 0)`, the additive fit is `c = 1/3`, `α = 0`. -/
example : additiveIntercept ![1, 1, 1] ![0, 1, 0] = 1 / 3 ∧
    additiveSlope ![1, 1, 1] ![0, 1, 0] = 0 := by
  constructor <;> norm_num [additiveIntercept, additiveSlope]

/-- Three individuals of unit weight with genotypes `0, 1, 2`: the additive intercept and slope
of their class sums minimize the loss of the additive scores, and the class means minimize the
loss of the genotype-specific scores. -/
example (z : Fin 3 → ℝ) (c α : ℝ) (s : Fin 3 → ℝ) :
    ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i *
        (additiveIntercept (classWeight (fun _ => 1) id) (classResponse (fun _ => 1) z id) +
          additiveSlope (classWeight (fun _ => 1) id) (classResponse (fun _ => 1) z id) *
            (id i : ℕ) - z i) ^ 2 ≤
      ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * (c + α * (id i : ℕ) - z i) ^ 2 ∧
    ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i *
        (classResponse (fun _ => 1) z id (id i) / classWeight (fun _ => 1) id (id i) - z i) ^ 2 ≤
      ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * (s (id i) - z i) ^ 2 := by
  have hW : classWeight (fun _ : Fin 3 => (1 : ℝ)) id = ![1, 1, 1] := by
    funext k
    fin_cases k <;> simp [classWeight, Finset.filter_eq']
  refine ⟨(additive_isMinimizer (fun _ => zero_le_one) z id ?_ c α).1,
    (genotypeSpecific_isMinimizer (fun _ => zero_le_one) z id s).1⟩
  rw [hW]
  norm_num

-- One individual with genotype `1`.
private def g₁ : Fin 1 → Fin 3 := fun _ => 1

/-- One individual of unit weight with genotype `1` and response `1` has the class sums
`W = (0, 1, 0)` and `U = (0, 1, 0)`. -/
example : classWeight (fun _ => (1 : ℝ)) g₁ = ![0, 1, 0] ∧
    classResponse (fun _ => (1 : ℝ)) (fun _ => 1) g₁ = ![0, 1, 0] := by
  constructor <;> funext k <;> fin_cases k <;> simp [classWeight, classResponse, g₁]

/-- For those class sums, `W₀ W₁ + W₁ W₂ + 4 W₀ W₂ = 0`: the additive intercept and slope, read
with `x / 0 = 0`, are `0` and `0`, whose score has loss `1`, while the intercept `1` and the slope
`0` have loss `0`. -/
example : additiveIntercept ![0, 1, 0] ![0, 1, 0] = 0 ∧ additiveSlope ![0, 1, 0] ![0, 1, 0] = 0 ∧
    ∑ i, (1 : ℝ) * (0 + 0 * (g₁ i : ℕ) - 1) ^ 2 = 1 ∧
    ∑ i, (1 : ℝ) * (1 + 0 * (g₁ i : ℕ) - 1) ^ 2 = 0 := by
  refine ⟨by norm_num [additiveIntercept], by norm_num [additiveSlope], by simp, by simp⟩

/-- The step's first clause for one case at log-odds `0`: the working response is
`(y* - σ(0)) / w` with `y* = (1 + 1) / 2`. -/
example : workingResponse 1 0 = ((1 + 1) / 2 - sigmoid 0) / workingWeight 0 :=
  ((genoBoost_step (X := Fin 1) (V := Unit) id (fun _ => 1) (fun _ => Or.inl rfl) (fun _ => 0)
    (fun _ _ => 0)).1 0).2.2

/-- The working response of iteratively reweighted least squares, for the identity design, the
labels `y* = (1 + y) / 2`, the mean `σ` and the weight `workingWeight`, is the log-odds plus
`workingResponse`. -/
example {N : ℕ} (y : Fin N → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) (θ : Fin N → ℝ) (i : Fin N) :
    MathlibExt.Probability.Statistics.GLM.IRLS.workingResponse (1 : Matrix (Fin N) (Fin N) ℝ)
        (fun j => (1 + y j) / 2) sigmoid workingWeight θ i =
      θ i + workingResponse (y i) (θ i) := by
  have h := ((genoBoost_step id y hy θ fun (_ : Unit) _ => (0 : Fin 3)).1 i).2.2
  simp only [id] at h
  rw [MathlibExt.Probability.Statistics.GLM.IRLS.workingResponse, Matrix.one_mulVec, h]

/-- The boosting update with learning rate `1/2` adds half the score. -/
example (F f : ℕ → ℝ) (x : ℕ) : boostUpdate F (1 / 2) f x = F x + f x / 2 := by
  rw [boostUpdate]
  ring

end DomainsTest.Biology.StatisticalGenetics.GenoBoost
