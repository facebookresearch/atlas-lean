/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.List.FinRange

/-!
# Relative-error model of the shifted softmax algorithm

A two-pass shifted softmax with explicit relative errors at each arithmetic operation,
including exponential evaluation. The denominator uses a left-to-right sum of all shifted
weights except the selected maximizing index, then adds one. The numerator still uses the
computed exponential at every index, including the maximizing index.

See P. Blanchard, D. J. Higham and N. J. Higham, *Accurately computing the log-sum-exp
and softmax functions*, IMA Journal of Numerical Analysis 41(4) (2021), 2311–2330,
Algorithm 4.1, lines 1–6 and 8–10.
-/

namespace Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax

/-- Relative errors for the two-pass calculation. The sum error at the skipped index is unused.
The addition of one may be recomputed with a separate error for each output coordinate. -/
public structure Errors (n : ℕ) where
  subtract : Fin n → ℝ
  exp : Fin n → ℝ
  addWeight : Fin n → ℝ
  addOne : Fin n → ℝ
  divide : Fin n → ℝ

/-- Each error is bounded in absolute value by the unit roundoff `u`. -/
public def Errors.Bounded {n : ℕ} (e : Errors n) (u : ℝ) : Prop :=
  (∀ i, |e.subtract i| ≤ u) ∧ (∀ i, |e.exp i| ≤ u) ∧ (∀ i, |e.addWeight i| ≤ u) ∧
    (∀ i, |e.addOne i| ≤ u) ∧ (∀ i, |e.divide i| ≤ u)

/-- The shifted exponential weight, with one relative error for subtraction and one for `exp`. -/
public noncomputable def roundedWeight {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (e : Errors n)
    (i : Fin n) : ℝ :=
  Real.exp ((x i - x k) * (1 + e.subtract i)) * (1 + e.exp i)

/-- The formula for the rounded shifted exponential uses the rounded difference as input. -/
public theorem roundedWeight_eq {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (e : Errors n)
    (i : Fin n) : roundedWeight x k e i =
    Real.exp ((x i - x k) * (1 + e.subtract i)) * (1 + e.exp i) := by
  simp only [roundedWeight]

/-- Sum the weights in index order from zero, skipping `k` without performing an addition there.
Each other step rounds the sum of the previous accumulator and the next weight. -/
public noncomputable def roundedSum {n : ℕ} (k : Fin n) (w δ : Fin n → ℝ) : ℝ :=
  (List.finRange n).foldl (fun s i => if i = k then s else (s + w i) * (1 + δ i)) 0

/-- The ordered recurrence for the rounded sum over indices other than `k`. -/
public theorem roundedSum_eq {n : ℕ} (k : Fin n) (w δ : Fin n → ℝ) :
    roundedSum k w δ =
      (List.finRange n).foldl (fun s i => if i = k then s else (s + w i) * (1 + δ i)) 0 := by
  simp only [roundedSum]

/-- Evaluate the two-pass shifted softmax with the prescribed relative errors. The caller chooses
`k`; the error bound applies when it indexes a largest input. Real division is totalized, but
under errors of magnitude strictly below one the modeled denominator is positive. -/
public noncomputable def eval {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (e : Errors n) : Fin n → ℝ :=
  let w := roundedWeight x k e
  let s := roundedSum k w e.addWeight
  fun i => (w i / ((1 + s) * (1 + e.addOne i))) * (1 + e.divide i)

/-- Each output uses a rounded addition of one followed by a rounded division. -/
public theorem eval_apply {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (e : Errors n) (i : Fin n) :
    eval x k e i =
      (roundedWeight x k e i / ((1 + roundedSum k (roundedWeight x k e) e.addWeight) *
        (1 + e.addOne i))) * (1 + e.divide i) := by
  simp only [eval]

end Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax
