/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Privacy.HistogramToRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the conversion from add/remove to replace-one privacy

Check the common deletion for concrete rows, the empty-database boundary, and the two-step budget
on Bernoulli event probabilities, independently of the conversion theorem. A client instantiates
the theorem for a probability-valued histogram mechanism.
-/

open Cslib.Crypto.Privacy MeasureTheory
open scoped ENNReal

private def leftRows : Fin 3 → Bool := ![false, false, true]
private def rightRows : Fin 3 → Bool := ![false, true, true]
private def deletedRows : Fin 2 → Bool := ![false, true]

-- A replacement in the middle row is permitted on rows.
example : hammingAdj leftRows rightRows :=
  Or.inr ⟨1, by decide⟩

-- The left, deleted, and right databases have histograms (2,1), (1,1), and (1,2).
example :
    (List.ofFn leftRows).count false = 2 ∧ (List.ofFn leftRows).count true = 1 ∧
    (List.ofFn deletedRows).count false = 1 ∧ (List.ofFn deletedRows).count true = 1 ∧
    (List.ofFn rightRows).count false = 1 ∧ (List.ofFn rightRows).count true = 2 := by decide

-- Each step has integer ℓ₁ distance one, but the replacement itself has distance two.
example :
    (∑ b : Bool, |((List.ofFn leftRows).count b : ℤ) - (List.ofFn deletedRows).count b|) = 1 ∧
    (∑ b : Bool, |((List.ofFn deletedRows).count b : ℤ) - (List.ofFn rightRows).count b|) = 1 ∧
    (∑ b : Bool, |((List.ofFn leftRows).count b : ℤ) - (List.ofFn rightRows).count b|) = 2 := by
  decide

example (S T : Fin 0 → Bool) :
    hammingAdj S T ∧ ∀ b : Bool, (List.ofFn S).count b = 0 := by
  exact ⟨Or.inl (funext fun i ↦ i.elim0), fun b ↦ by simp⟩

-- For ε = log 2 and δ = 1/10, each step and the final bound are attained on an event
-- with probabilities 7/10, 3/10, and 1/10 along the chain.
example :
    (7 / 10 : ℝ) = Real.exp (Real.log 2) * (3 / 10) + 1 / 10 ∧
    (3 / 10 : ℝ) = Real.exp (Real.log 2) * (1 / 10) + 1 / 10 ∧
    (7 / 10 : ℝ) = Real.exp (2 * Real.log 2) * (1 / 10) +
      (1 + Real.exp (Real.log 2)) * (1 / 10) := by
  rw [two_mul (Real.log 2), Real.exp_add]
  norm_num [Real.exp_log (by norm_num : 0 < (2 : ℝ))]

-- At ε = 0 the budget is (0, 2δ), with no division by exp ε - 1.
example {Ω : Type*} [MeasurableSpace Ω] {M : (Bool → ℕ) → Measure Ω}
    [∀ x, IsProbabilityMeasure (M x)] {δ : ℝ≥0∞}
    (h : DifferentiallyPrivate histogramAdj M 0 δ) :
    DifferentiallyPrivate hammingAdj
      (fun S : Fin 3 → Bool ↦ M (fun b ↦ (List.ofFn S).count b)) 0 (2 * δ) ∧
    ∀ S : Fin 3 → Bool, M (fun b ↦ (List.ofFn S).count b) Set.univ = 1 := by
  constructor
  · simpa only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_add_one_eq_two] using
      h.add_remove_to_replace_one (n := 3) le_rfl
  · exact fun _ ↦ measure_univ
