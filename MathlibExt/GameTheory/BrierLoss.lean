/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ProperScoring
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Brier loss and the quadratic reward

Brier's categorical loss sums squared errors over **all** coordinates. Its negative is twice
`quadraticRule` minus one. The common one-indicator binary loss uses only the success coordinate;
its excess risk is the square of the error in the reported success probability.

References: G. W. Brier, “Verification of forecasts expressed in terms of probability”,
*Monthly Weather Review* 78 (1950), pp. 1–3, eq. (2); T. Gneiting and A. Raftery, “Strictly
Proper Scoring Rules, Prediction, and Estimation”, JASA 102 (2007), §3.1, Example 1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ProperScoring

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

/-- For any weights `p` and report `q`, rescaling the rule by `b` and adding a payment `c i`
that depends only on the outcome rescales the expected score by `b` and adds `∑ i, p i * c i`. -/
theorem expectedScore_affine {X : Type*} [Fintype X] (S : ScoringRule X)
    (p q c : X → ℝ) (b : ℝ) :
    expectedScore X (fun r i => b * S r i + c i) p q =
      b * expectedScore X S p q + ∑ i, p i * c i := by
  simp only [expectedScore, mul_add, Finset.sum_add_distrib, mul_left_comm (p _) b,
    Finset.mul_sum]

/-- If `S` is proper, `0 ≤ b`, and `c i` depends only on the outcome, then the reward
`b * S q i + c i` is proper. At `b = 0` it is independent of `q`, so all reports tie. -/
theorem IsProper.affine {X : Type*} [Fintype X] {S : ScoringRule X} (h : IsProper X S)
    {b : ℝ} (hb : 0 ≤ b) (c : X → ℝ) : IsProper X (fun r i => b * S r i + c i) := by
  intro p q hp hq
  simp only [expectedScore_affine]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h p q hp hq) hb) _

/-- Positive rescaling and an outcome payment independent of the report preserve strict propriety.
For constant offsets see Waggoner, NETS 412 (2017), Lecture 23, §1.2, exercises. -/
theorem IsStrictlyProper.affine {X : Type*} [Fintype X] {S : ScoringRule X}
    (h : IsStrictlyProper X S) {b : ℝ} (hb : 0 < b) (c : X → ℝ) :
    IsStrictlyProper X (fun r i => b * S r i + c i) := by
  constructor
  · exact h.1.affine hb.le c
  · intro p q hp hq he
    simp only [expectedScore_affine, add_left_inj] at he
    exact h.2 p q hp hq (mul_left_cancel₀ hb.ne' he)

/-- Realized categorical Brier loss at outcome `i` (Brier 1950, eq. (2), one forecast). -/
noncomputable def brierLoss {X : Type*} [Fintype X] [DecidableEq X] (q : X → ℝ) (i : X) : ℝ :=
  ∑ j, (q j - if j = i then 1 else 0) ^ 2

/-- Negative categorical Brier loss is twice the quadratic reward minus one:
`-brierLoss q i = 2 * quadraticRule X q i - 1`. This identity holds for every real vector `q`. -/
theorem neg_brierLoss_eq {X : Type*} [Fintype X] [DecidableEq X] (q : X → ℝ) (i : X) :
    -brierLoss q i = 2 * quadraticRule X q i - 1 := by
  have term (j : X) : (q j - if j = i then 1 else 0) ^ 2 =
      q j ^ 2 + if j = i then 1 - 2 * q i else 0 := by
    by_cases h : j = i
    · subst j; simp; ring
    · simp [h]
  simp only [brierLoss, term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, quadraticRule]
  ring

/-- When coordinate one has reported probability `q`, the two squared categorical errors are
identical. Binary categorical Brier loss therefore doubles the single-indicator loss. -/
theorem brierLoss_binary (q : ℝ) (i : Fin 2) :
    brierLoss ![1 - q, q] i = 2 * ((if i = 1 then 1 else 0) - q) ^ 2 := by
  fin_cases i <;> simp [brierLoss, Fin.sum_univ_two] <;> ring

/-- Reporting the belief uniquely minimizes expected categorical Brier loss. -/
theorem isStrictlyProper_neg_brierLoss (X : Type*) [Fintype X] [DecidableEq X] :
    IsStrictlyProper X (fun q i => -brierLoss q i) := by
  simpa only [neg_brierLoss_eq, sub_eq_add_neg] using
    (quadraticRule_isStrictlyProper X).affine (b := 2) (by norm_num) (fun _ => -1)

/-- The exact excess expected categorical Brier loss is the squared coordinate distance. -/
theorem brierLoss_regret {X : Type*} [Fintype X] [DecidableEq X] (p q : X → ℝ)
    (hp : IsSimplex p) :
    (∑ i, p i * brierLoss q i) - (∑ i, p i * brierLoss p i) = ∑ i, (p i - q i) ^ 2 := by
  have risk (r : X → ℝ) : (∑ i, p i * brierLoss r i) =
      1 + (∑ j, r j ^ 2) - 2 * ∑ i, p i * r i := by
    have term (i : X) : p i * brierLoss r i =
        p i * (1 + ∑ j, r j ^ 2) - 2 * (p i * r i) := by
      have h := neg_brierLoss_eq r i
      simp only [quadraticRule] at h
      linear_combination -p i * h
    simp only [term, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      (isSimplex_iff p).mp hp |>.2, one_mul]
  have sq (i : X) : (p i - q i) ^ 2 = p i ^ 2 + q i ^ 2 - 2 * (p i * q i) := by ring
  simp only [risk, sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← pow_two]
  ring

/-- For a Bernoulli outcome with success probability `p`, the one-indicator squared prediction
loss has risk `p(1-p) + (q-p)²`, including `p = 0` and `p = 1`. -/
theorem integral_bernoulli_squared_error (p : unitInterval) (q : ℝ) :
    ∫ y, (y - q) ^ 2 ∂(ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) =
      (p : ℝ) * (1 - p) + (q - p) ^ 2 := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

end MathlibExt.GameTheory.ProperScoring
