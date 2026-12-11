/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstUnequalDigit
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory.FirstUnequalDigit
open scoped ENNReal

-- Once the first two comparisons settle the result, arbitrary later digits cannot reverse it.
example (d u : ℕ → Fin 2) (h₀ : u 0 = d 0) (h₁ : u 1 < d 1) (j : ℕ) :
    scan d u (j + 2) = some true := by
  induction j with
  | zero => simp [scan, h₀, h₁.ne, h₁]
  | succ j ih => rw [Nat.succ_add, scan, ih]; rfl

-- The all-one and all-zero fractional expansions realize both endpoints, without a special toss.
example : tapeLaw {u | ∃ j, scan (fun _ ↦ 1) u j = some true} = 1 ∧
    tapeLaw {u | ∃ j, scan (fun _ ↦ 0) u j = some true} = 0 := by
  rw [prob_heads, prob_heads]
  have h₁ : Real.ofDigits (fun _ ↦ (1 : Fin 2)) = 1 := Real.ofDigits_const_last_eq_one 1
  rw [h₁]
  simp [Real.ofDigits, Real.ofDigitsTerm]

-- The same dyadic bias can be represented by a leading one or by an infinite suffix of ones.
example : let d : ℕ → Fin 2 := fun j ↦ if j = 0 then 1 else 0
    let e : ℕ → Fin 2 := fun j ↦ if j = 0 then 0 else 1
    tapeLaw {u | ∃ j, scan d u j = some true} = tapeLaw {u | ∃ j, scan e u j = some true} := by
  dsimp only
  rw [prob_heads, prob_heads]
  congr 1
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1, Real.ofDigits_eq_sum_add_ofDigits (fun j ↦ if j = 0 then 0 else (1 : Fin 2)) 1]
  have h₁ : Real.ofDigits (fun _ ↦ (1 : Fin 2)) = 1 := Real.ofDigits_const_last_eq_one 1
  simp [Real.ofDigitsTerm, h₁, show Real.ofDigits (fun _ ↦ (0 : Fin 2)) = 0 by
    simp [Real.ofDigits, Real.ofDigitsTerm]]

-- Unit charge measures the toss count. Polynomial digit costs are handled by the stronger theorem.
example (d : ℕ → Fin 2) :
    (∫⁻ u, ∑' j, {v | scan d v j = none}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂tapeLaw) = 2 := by
  simpa only [Nat.cast_one, one_mul] using
    (expected_charge d (fun _ ↦ 1)).trans (by simp)
