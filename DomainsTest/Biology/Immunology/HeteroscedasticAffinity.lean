/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Immunology.HeteroscedasticAffinity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tests for the heteroscedastic Gaussian likelihood of measured binding affinities.

* one example: the term of a measurement, a violated and a satisfied bound of each direction, a
  mean on the bound, the convention at a zero variance, and a presentation probability `0` or `1`
  that rules out the observed label;
* a single upper bound, scored with its whole Gaussian negative log-likelihood: the parameters that
  satisfy the bound minimise the loss;
* a training set of three examples under an intercept model `μ_θ(x) = θ` with the
  input-dependent variances `1`, `4` and `9`: a measurement `2`; an upper bound `0` and the
  presentation label `false`; and an unobserved affinity with the presentation label `true`. At
  `θ = 1` the bound is violated and the affinity loss is `5/8 + (log (2π) + log (8π)) / 2`; with a
  predicted presentation probability `1/2` the joint loss adds `log 2` for each presentation label.
  At `θ = 0` the bound is satisfied and only the measurement counts;
* the results on these data: the Gaussian negative log-likelihood, maximum likelihood as minimum
  loss (whose variance hypothesis these data satisfy), the least-squares reduction under a constant
  variance, and the stationary variance `(a - m) ^ 2`. -/

open Real ProbabilityTheory
open scoped NNReal
open Domains.Biology.Immunology.HeteroscedasticAffinity

namespace DomainsTest.Biology.Immunology.HeteroscedasticAffinity

/-! ### One example -/

/-- A measurement `3` under the mean `1` and the variance `4`:
`((3 - 1) ^ 2 / 4 + log (2π · 4)) / 2`. -/
example : affinityTerm 1 4 (.exact 3) = (1 + log (8 * π)) / 2 := by
  norm_num [affinityTerm]
  ring_nf

/-- An upper bound `0` that the mean `1` violates counts as a measurement at the bound. -/
example : affinityTerm 1 4 (.atMost 0) = (1 / 4 + log (8 * π)) / 2 := by
  norm_num [affinityTerm]
  ring_nf

/-- An upper bound `2` that the mean `1` satisfies contributes nothing. -/
example : affinityTerm 1 4 (.atMost 2) = 0 := by
  norm_num [affinityTerm]

/-- A lower bound `3` that the mean `1` violates counts as a measurement at the bound. -/
example : affinityTerm 1 4 (.atLeast 3) = (1 + log (8 * π)) / 2 := by
  norm_num [affinityTerm]
  ring_nf

/-- A lower bound `0` that the mean `1` satisfies contributes nothing. -/
example : affinityTerm 1 4 (.atLeast 0) = 0 := by
  norm_num [affinityTerm]

/-- The bounds are inclusive: a mean on the bound satisfies it, from either side. -/
example (v : ℝ≥0) : affinityTerm 1 v (.atMost 1) = 0 ∧ affinityTerm 1 v (.atLeast 1) = 0 :=
  ⟨affinityTerm_atMost_of_le v le_rfl, affinityTerm_atLeast_of_le v le_rfl⟩

/-- The general lemmas give the same violated bounds. -/
example : affinityTerm 1 4 (.atMost 0) = affinityTerm 1 4 (.exact 0) ∧
    affinityTerm 1 4 (.atLeast 3) = affinityTerm 1 4 (.exact 3) :=
  ⟨affinityTerm_atMost_of_lt 4 (by norm_num), affinityTerm_atLeast_of_lt 4 (by norm_num)⟩

/-- At a zero variance the term takes Lean's conventions `r / 0 = 0` and `log 0 = 0`: it is `0`
whatever the residual, and no log-likelihood. -/
example (m a : ℝ) : affinityTerm m 0 (.exact a) = 0 := by
  simp [affinityTerm]

/-- The term of a measurement is its Gaussian negative log-likelihood: for the standard Gaussian
at its mean the term is `log (2π) / 2`, so the density there is `(2π)^(-1/2)`. -/
example : -log (gaussianPDFReal 0 1 0) = log (2 * π) / 2 := by
  rw [← affinityTerm_exact_eq_neg_log_gaussianPDFReal]
  norm_num [affinityTerm]

/-- At a zero variance both sides of the negative log-likelihood identity are `0`. -/
example (m a : ℝ) : affinityTerm m 0 (.exact a) = -log (gaussianPDFReal m 0 a) :=
  affinityTerm_exact_eq_neg_log_gaussianPDFReal m 0 a

/-! ### A single upper bound

One example whose label is the upper bound `0`, under the intercept model `μ_θ = θ` and the
variance `1/2`. The loss is `0` for `θ ≤ 0` and `θ ^ 2 + log π / 2` for `θ > 0`, which is positive
as `π > 1`: the parameters that satisfy the bound are the minimisers, as for the source's loss. -/

/-- The loss of the single bound at a parameter that violates it. -/
example (θ : ℝ) (hθ : 0 < θ) :
    affinityLoss (fun θ (_ : Unit) => θ) (fun _ _ => 1 / 2) id (fun _ => some (.atMost 0)) θ =
      θ ^ 2 + log π / 2 := by
  simp [affinityLoss, affinityTerm, hθ]
  ring_nf

/-- A parameter that satisfies the bound minimises the loss. -/
example : IsMinOn
    (affinityLoss (fun θ (_ : Unit) => θ) (fun _ _ => 1 / 2) id (fun _ => some (.atMost 0)))
    Set.univ 0 := by
  intro θ _
  have hπ : 0 < log π := log_pos (by linarith [two_le_pi])
  simp only [Set.mem_ofPred_eq, affinityLoss, Finset.univ_unique, Finset.sum_singleton,
    Option.elim]
  rw [affinityTerm_atMost_of_le _ le_rfl]
  rcases le_or_gt θ 0 with h | h
  · rw [affinityTerm_atMost_of_le _ h]
  · simp only [affinityTerm, h, ite_true]
    have h1 : log (2 * π * ((1 / 2 : ℝ≥0) : ℝ)) = log π := by
      rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, show 2 * π * (1 / 2 : ℝ) = π by ring]
    have h2 : 0 ≤ (0 - θ) ^ 2 / ((1 / 2 : ℝ≥0) : ℝ) := by positivity
    rw [h1]
    linarith

/-- The cross-entropy of a presentation label is the textbook `-(y log p + (1 - y) log (1 - p))`
with `y ∈ {0, 1}`. -/
example (b : Bool) (p : ℝ) :
    -log (if b then p else 1 - p) =
      -((if b then 1 else 0) * log p + (1 - if b then 1 else 0) * log (1 - p)) := by
  cases b <;> simp

/-- Outside `0 < p < 1` the presentation summand is a real expression, not a log loss: a ligand
predicted with probability `0`, or a non-ligand with probability `1`, adds `-log 0 = 0` to the
joint loss, where its Bernoulli log loss is `+∞`. -/
example (b : Bool) :
    jointLoss (fun (_ : ℝ) (_ : Unit) => (0 : ℝ)) (fun _ _ => 1) (fun _ _ => if b then 0 else 1)
      id (fun _ => none) (fun _ => some b) 0 = 0 := by
  cases b <;> simp [jointLoss, affinityLoss]

/-! ### The stationary variance

For the measurement `3` under the mean `1`, the squared residual is `4`. -/

/-- The term is stationary in the variance at `4`. -/
example : deriv (fun s : ℝ => affinityTerm 1 s.toNNReal (.exact 3)) 4 = 0 :=
  (deriv_affinityTerm_exact_var_eq_zero_iff 1 3 (by norm_num)).2 (by norm_num)

/-- It is not stationary at the variance `1`. -/
example : deriv (fun s : ℝ => affinityTerm 1 s.toNNReal (.exact 3)) 1 ≠ 0 := by
  rw [Ne, deriv_affinityTerm_exact_var_eq_zero_iff 1 3 one_pos]
  norm_num

/-- The variance `4` minimises the term over the positive variances, here against the variance
`1`, whose term is `2 + log (2π) / 2`. -/
example : affinityTerm 1 4 (.exact 3) ≤ affinityTerm 1 1 (.exact 3) := by
  have h := isMinOn_affinityTerm_exact_var 1 (a := 3) (by norm_num)
  have h4 : ((3 - 1 : ℝ) ^ 2).toNNReal = 4 := by
    rw [show ((3 - 1 : ℝ) ^ 2) = ((4 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]
  rw [h4] at h
  exact h (show (1 : ℝ≥0) ≠ 0 from one_ne_zero)

/-- At the variance `1` the term is `2 + log (2π) / 2`, and at the variance `4` it is
`(1 + log (8π)) / 2`, less by `(3 - log 4) / 2`. -/
example : affinityTerm 1 1 (.exact 3) = 2 + log (2 * π) / 2 := by
  norm_num [affinityTerm]
  ring

/-! ### A training set of three examples -/

/-- The intercept model: the predicted mean is the parameter. -/
def mean : ℝ → Fin 3 → ℝ := fun θ _ => θ

/-- The input-dependent predicted variances `1`, `4` and `9`. -/
noncomputable def var : ℝ → Fin 3 → ℝ≥0 := fun _ => ![1, 4, 9]

/-- The predicted presentation probability `1/2`. -/
noncomputable def prob : ℝ → Fin 3 → ℝ := fun _ _ => 1 / 2

/-- The affinity labels: a measurement `2`, an upper bound `0`, and an unobserved affinity. -/
noncomputable def labels : Fin 3 → Option AffinityLabel := ![some (.exact 2), some (.atMost 0), none]

/-- The presentation labels: unobserved, not a ligand, a ligand. -/
def presented : Fin 3 → Option Bool := ![none, some false, some true]

/-- At `θ = 1` the bound `0` is violated:
`(1 + log (2π)) / 2 + (1/4 + log (8π)) / 2 = 5/8 + (log (2π) + log (8π)) / 2`. -/
example : affinityLoss mean var id labels 1 = 5 / 8 + (log (2 * π) + log (8 * π)) / 2 := by
  norm_num [affinityLoss, Fin.sum_univ_three, labels, mean, var, affinityTerm]
  ring_nf

/-- At `θ = 0` the bound `0` is satisfied, and only the measurement counts:
`(4 + log (2π)) / 2`. -/
example : affinityLoss mean var id labels 0 = 2 + log (2 * π) / 2 := by
  norm_num [affinityLoss, Fin.sum_univ_three, labels, mean, var, affinityTerm]
  ring

/-- The joint loss at `θ = 1` adds `-log (1 - 1/2) = log 2` for the label `false` and
`-log (1/2) = log 2` for the label `true`. -/
example : jointLoss mean var prob id labels presented 1 =
    5 / 8 + (log (2 * π) + log (8 * π)) / 2 + 2 * log 2 := by
  simp [jointLoss, affinityLoss, Fin.sum_univ_three, labels, presented, mean, var, prob,
    affinityTerm]
  rw [show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, log_inv]
  ring_nf

/-- Without presentation labels the joint loss is the affinity loss. -/
example (θ : ℝ) :
    jointLoss mean var prob id labels (fun _ => none) θ = affinityLoss mean var id labels θ :=
  jointLoss_of_forall_eq_none mean var prob id labels (fun _ => rfl) θ

/-! ### Measured affinities -/

/-- The variances of the training set are positive, as the likelihood results ask. -/
theorem var_ne_zero (θ : ℝ) (i : Fin 3) : var θ i ≠ 0 := by
  fin_cases i <;> simp [var]

/-- The measured affinities `2`, `0` and `5`. -/
def measured : Fin 3 → ℝ := ![2, 0, 5]

/-- On measurements, the affinity loss is the Gaussian negative log-likelihood. -/
example (θ : ℝ) :
    affinityLoss mean var id (fun i => some (.exact (measured i))) θ =
      -log (∏ i, gaussianPDFReal (mean θ i) (var θ i) (measured i)) :=
  affinityLoss_exact_eq_neg_log_prod_gaussianPDFReal (x := id) measured (var_ne_zero θ)

/-- On measurements, the affinity loss is the precision-weighted squared residuals and the
log-variances, halved, plus `3 log (2π) / 2`. -/
example (θ : ℝ) :
    affinityLoss mean var id (fun i => some (.exact (measured i))) θ =
      ((2 - θ) ^ 2 / 1 + log 1 + (0 - θ) ^ 2 / 4 + log 4 + (5 - θ) ^ 2 / 9 + log 9) / 2 +
        3 * log (2 * π) / 2 := by
  rw [affinityLoss_exact_of_ne_zero (x := id) measured (var_ne_zero θ)]
  norm_num [Fin.sum_univ_three, measured, mean, var]
  ring

/-- Maximum likelihood over all parameters is minimum affinity loss. -/
example (θ₀ : ℝ) :
    IsMaxOn (fun θ => ∏ i, gaussianPDFReal (mean θ i) (var θ i) (measured i)) Set.univ θ₀ ↔
      IsMinOn (affinityLoss mean var id fun i => some (.exact (measured i))) Set.univ θ₀ :=
  isMaxOn_prod_gaussianPDFReal_iff_isMinOn_affinityLoss (x := id) measured (Set.mem_univ θ₀)
    fun θ _ => var_ne_zero θ

/-- Under the constant variance `4`, the affinity loss is the sum of squared residuals over `8`
plus `3 log (8π) / 2`. -/
example (θ : ℝ) :
    affinityLoss mean (fun _ _ => 4) id (fun i => some (.exact (measured i))) θ =
      ((2 - θ) ^ 2 + (0 - θ) ^ 2 + (5 - θ) ^ 2) / 8 + 3 * log (8 * π) / 2 := by
  rw [affinityLoss_const_var]
  norm_num [Fin.sum_univ_three, measured, mean]
  ring_nf

/-- Under the constant variance `4`, the affinity loss of the intercept model is minimised at the
mean `7/3` of the measurements, the least-squares estimate. -/
example :
    IsMinOn (affinityLoss mean (fun _ _ => 4) id fun i => some (.exact (measured i)))
      Set.univ (7 / 3) := by
  rw [isMinOn_affinityLoss_const_var_iff (by norm_num)]
  intro θ _
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, measured, mean, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  nlinarith [sq_nonneg (θ - 7 / 3)]

end DomainsTest.Biology.Immunology.HeteroscedasticAffinity
