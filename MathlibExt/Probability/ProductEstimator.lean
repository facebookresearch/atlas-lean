/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# A product estimator from Boolean trials

A stage estimate is its fraction of successful trials. The product estimator
multiplies the stage estimates, rather than pooling the trials across stages.
The definitions describe each realized sample, without assumptions on its law.

## References

- David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, second
  edition, AMS, 2017, proof of Theorem 14.14, pp. 211–212 (the variables
  `W_k` in (14.24) and their product before (14.27)).
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Probability.ProductEstimator

/-- The fraction of `true` outcomes in a batch, with value zero for an empty batch. -/
noncomputable def successFraction {a : ℕ} (samples : Fin a → Bool) : ℝ :=
  (∑ j, if samples j then (1 : ℝ) else 0) / (a : ℝ)

/-- Multiply the success fractions of the stages. The empty product is one. -/
noncomputable def estimate {n a : ℕ} (trials : Fin n → Fin a → Bool) : ℝ :=
  ∏ i, successFraction (trials i)

/-- A success fraction is nonnegative, including the empty batch. -/
theorem successFraction_nonneg {a : ℕ} (samples : Fin a → Bool) :
    0 ≤ successFraction samples :=
  div_nonneg (Finset.sum_nonneg fun j _ => by split <;> simp) (Nat.cast_nonneg a)

/-- A batch has at most one success per trial. -/
theorem successFraction_le_one {a : ℕ} (samples : Fin a → Bool) :
    successFraction samples ≤ 1 := by
  by_cases ha : a = 0
  · subst a
    simp [successFraction]
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  unfold successFraction
  rw [div_le_iff₀ ha']
  calc
    (∑ j, if samples j then (1 : ℝ) else 0) ≤ ∑ _j : Fin a, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => by split <;> simp
    _ = 1 * (a : ℝ) := by simp

/-- A nonempty batch in which every trial succeeds has success fraction one. -/
theorem successFraction_eq_one_of_all_true {a : ℕ} (ha : 0 < a)
    (samples : Fin a → Bool) (hsamples : ∀ j, samples j = true) :
    successFraction samples = 1 := by
  have ha' : (a : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr ha)
  simp [successFraction, hsamples, ha']

/-- The product estimate lies in the unit interval. No independence is needed. -/
theorem estimate_mem_Icc {n a : ℕ} (trials : Fin n → Fin a → Bool) :
    estimate trials ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.prod_nonneg fun i _ => successFraction_nonneg (trials i)
  · unfold estimate
    have bound (s : Finset (Fin n)) : (∏ i ∈ s, successFraction (trials i)) ≤ 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact (mul_le_of_le_one_left
          (Finset.prod_nonneg fun j _ => successFraction_nonneg (trials j))
          (successFraction_le_one (trials i))).trans ih
    exact bound Finset.univ

/-- A single stage with no successful trials makes the entire estimate zero. -/
theorem estimate_eq_zero_of_no_success {n a : ℕ} (trials : Fin n → Fin a → Bool)
    (i : Fin n) (hi : ∀ j, trials i j = false) : estimate trials = 0 := by
  unfold estimate
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [successFraction, hi])

end MathlibExt.Probability.ProductEstimator
