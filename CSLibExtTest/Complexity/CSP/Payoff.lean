/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CSP.Payoff
import Mathlib.Tactic.NormNum

open Cslib.Complexity.CSP
open scoped BigOperators ENNReal

private noncomputable def constantPayoff : Unit → (Fin 0 → Fin 2) → Set.Icc (0 : ℝ) 1 :=
  fun _ _ => ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def constantInstance : PayoffInstance Empty constantPayoff where
  constraints := PMF.pure ((), Fin.elim0)

-- The empty assignment sees a single nullary constraint with payoff 1/2.
example : constantInstance.value Empty.elim = 1 / 2 := by
  rw [PayoffInstance.value_eq_sum, Finset.sum_eq_single ((), Fin.elim0)]
  · simp [constantInstance, constantPayoff]
  · intro c _ hc
    exact (hc (Subsingleton.elim _ _)).elim
  · simp

private noncomputable def payoff : Bool → (Fin 1 → Fin 2) → Set.Icc (0 : ℝ) 1 :=
  fun b _ => if b then ⟨1, by simp⟩ else ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def weighted : PayoffInstance Unit payoff where
  constraints := PMF.ofFintype (fun c => if c.1 then 3 / 4 else 1 / 4) (by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    apply ENNReal.div_self <;> norm_num)

-- The two weights and payoffs give 1/4 * 1/2 + 3/4 * 1 = 7/8, not their unweighted mean.
private theorem weighted_value (x : Unit → Fin 2) : weighted.value x = 7 / 8 := by
  rw [PayoffInstance.value_eq_sum, Fintype.sum_prod_type]
  norm_num [weighted, payoff, Fintype.sum_unique, Fintype.sum_bool, ENNReal.toReal_div]

-- The low-payoff term costs (1/4) * (1/2), while the other costs zero.
example (x : Unit → Fin 2) : weighted.toValuedCSP.evalSolution x = 1 / 8 := by
  rw [PayoffInstance.evalSolution_toValuedCSP, weighted_value]
  norm_num

-- Reuse the same fixed template with a point mass at its first constraint.
private noncomputable def oneTerm : PayoffInstance Unit payoff :=
  ⟨PMF.pure (false, fun _ => ())⟩

example (x : Unit → Fin 2) : oneTerm.value x = 1 / 2 := by
  rw [PayoffInstance.value_eq_sum, Finset.sum_eq_single (false, fun _ => ())]
  · simp [oneTerm, payoff]
  · intro c _ hc
    simp [oneTerm, PMF.pure_apply, hc]
  · simp

private def unaryZero : Set (Fin 1 → Fin 2) := {y | y 0 = 0}

private noncomputable def flipped : PMF ((Fin 1 → Fin 2) × (Fin 1 → Unit)) :=
  PMF.pure (fun _ => 1, fun _ => ())

private theorem flipped_value (a : Fin 2) :
    (PayoffInstance.ofMaxP unaryZero flipped).value (fun _ => a) = if a = 1 then 1 else 0 := by
  classical
  rw [PayoffInstance.value_ofMaxP, Finset.sum_filter]
  rw [Finset.sum_eq_single (fun _ => 1, fun _ => ())]
  · fin_cases a <;> simp [unaryZero, flipped]
  · intro c _ hc
    simp [flipped, PMF.pure_apply, hc]
  · simp

-- Shifting the unary zero predicate by one reverses which label satisfies it.
example : (PayoffInstance.ofMaxP unaryZero flipped).value (fun _ => (0 : Fin 2)) = 0 := by
  rw [flipped_value]
  norm_num

example : (PayoffInstance.ofMaxP unaryZero flipped).value (fun _ => (1 : Fin 2)) = 1 := by
  simp [flipped_value]

-- A client proves the optimum without reducing its implementation.
example : (PayoffInstance.ofMaxP unaryZero flipped).optimum = 1 := by
  have greatest := (PayoffInstance.ofMaxP unaryZero flipped).isGreatest_optimum
  apply le_antisymm
  · obtain ⟨x, hx⟩ := greatest.1
    rw [← hx]
    have h : x = fun _ => x () := funext fun u => by cases u; rfl
    rw [h, flipped_value]
    split <;> norm_num
  · have h := greatest.2 (Set.mem_range_self (fun _ => (1 : Fin 2)))
    simpa [flipped_value] using h
