/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Regret
import Mathlib.Algebra.BigOperators.Fin

/-!
# Binary correlated agreement on independent tasks

Two agents receive a pair of bits with joint law `P`. On each task they independently randomize
conditional on their signals, with fixed probabilities `a x` and `b y` of reporting one. The
agreement score pays one for equal reports on the same task and subtracts one for equal reports
on two independently drawn tasks. Its expectation factors through the determinant of the signal
table and the sensitivity of each report to its signal. This is a one-round payoff identity
under fixed reporting channels, not a convergence theorem for agents learning from history.

Source: S. Feng, F.-Y. Yu and Y. Chen, “Peer Prediction for Learning Agents”, NeurIPS 2022,
§2, equation (1), after the first round. The factorization below computes that payment.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CorrelatedAgreement

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

/-- Probability that independent binary reports match when their probabilities of one are `p`
and `q`. -/
def agreementProb (p q : ℝ) : ℝ := p * q + (1 - p) * (1 - q)

/-- Expected same-task agreement minus expected cross-task agreement for two independent tasks
with the same normalized binary signal law `P`. The reporting channels randomize independently.
For a raw unnormalized table this formula need not be an expected payment. -/
noncomputable def expectedPayment (P : Fin 2 × Fin 2 → ℝ) (a b : Fin 2 → unitInterval) : ℝ :=
  (∑ x, ∑ y, P (x, y) * agreementProb (a x) (b y)) -
    ∑ x, ∑ y, (∑ j, P (x, j)) * (∑ i, P (i, y)) * agreementProb (a x) (b y)

/-- For a normalized signal law the payoff is twice its determinant times the two reporting
slopes. In particular, changing both encodings from truthful to flipped preserves the payoff. -/
theorem expectedPayment_eq {P : Fin 2 × Fin 2 → ℝ} (hP : IsSimplex P)
    (a b : Fin 2 → unitInterval) :
    expectedPayment P a b = 2 * (P (0, 0) * P (1, 1) - P (0, 1) * P (1, 0)) *
      ((a 1 : ℝ) - a 0) * ((b 1 : ℝ) - b 0) := by
  have h := ((isSimplex_iff P).mp hP).2
  rw [Fintype.sum_prod_type] at h
  simp only [Fin.sum_univ_two] at h
  have h11 : P (1, 1) = 1 - P (0, 0) - P (0, 1) - P (1, 0) := by linarith
  simp only [expectedPayment, Fin.sum_univ_two, agreementProb, h11]
  ring

/-- For a normalized binary signal law, if either reporting channel ignores the signal, the
expected agreement payment is zero, even when the other agent uses the signal. -/
theorem expectedPayment_eq_zero_of_constant {P : Fin 2 × Fin 2 → ℝ} (hP : IsSimplex P)
    (a b : Fin 2 → unitInterval) (h : a 1 = a 0 ∨ b 1 = b 0) : expectedPayment P a b = 0 := by
  rw [expectedPayment_eq hP]
  rcases h with ha | hb <;> simp [*]

end MathlibExt.GameTheory.CorrelatedAgreement
