/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FlowVirtualWelfare
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for revenue and virtual welfare under flows

One bidder, one item and two types, of values `1` and `2` with probability `1/2` each.

* Myerson's flow sends `1/2` from the high type to the low type and `1` from the low type to `∅`.
  Its virtual values are `0` for the low type and `2` for the high type.
* Selling to the high type at price `2` binds both constraints that carry flow, so its revenue `1`
  equals its virtual welfare. Selling to the high type at price `3/2` leaves the high type strictly
  better off than reporting low, so its revenue `3/4` is below its virtual welfare `1`.
* The canonical flow of the two-value prior has virtual values `0` and `2`, so these are its
  discrete virtual values.
* With the feasible allocations in `[0, 1]`, the optimal BIC and BIR revenue is `1`, attained by a
  mechanism whose revenue equals its virtual welfare under some flow.
-/

open MathlibExt.GameTheory.MechanismDesign.FlowVirtualWelfare
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (FiniteValuePrior)

namespace MathlibExtTest.GameTheory.MechanismDesign.FlowVirtualWelfare

/-- The values: type `0` values the item at `1`, type `1` at `2`. -/
def val : Unit → Fin 2 → Unit → ℝ := fun _ t _ => ![1, 2] t

/-- The weights: probability `1/2` for each type. -/
noncomputable def wt : Unit → Fin 2 → ℝ := fun _ _ => 1 / 2

/-- Myerson's flow: `1/2` from the high type to the low type, and `1` from the low type to `∅`. -/
noncomputable def myersonFlow : Unit → Fin 2 → Option (Fin 2) → ℝ
  | _, 1, some 0 => 1 / 2
  | _, 0, none => 1
  | _, _, _ => 0

theorem isFlow_myersonFlow : ∀ i, IsFlow (wt i) (myersonFlow i) := by
  intro i
  refine ⟨fun t r => ?_, fun t => ?_⟩
  · fin_cases t <;> rcases r with _ | s <;> try fin_cases s
    all_goals simp [myersonFlow]
  · fin_cases t <;> norm_num [wt, myersonFlow, Fintype.sum_option, Fin.sum_univ_two]

theorem flowVirtualValue_myersonFlow (t : Fin 2) :
    flowVirtualValue (val ()) (wt ()) (myersonFlow ()) t () = ![0, 2] t := by
  fin_cases t <;> norm_num [flowVirtualValue, val, wt, myersonFlow, Fin.sum_univ_two]

/-- Selling to the high type at price `c`. -/
def postedAlloc : Unit → Fin 2 → Unit → ℝ := fun _ t _ => ![0, 1] t

/-- The payments of the posted price `c`. -/
def postedPay (c : ℝ) : Unit → Fin 2 → ℝ := fun _ t => ![0, c] t

theorem isBICAndBIR_posted {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (i : Unit) :
    IsBICAndBIR (val i) (postedAlloc i) (postedPay c i) := by
  intro t r
  fin_cases t <;> rcases r with _ | s <;> try fin_cases s
  all_goals simp [reportUtility, val, postedAlloc, postedPay]
  all_goals linarith

/-- At price `2`, revenue equals virtual welfare: both constraints carrying flow bind. -/
example : revenue wt (postedPay 2) = virtualWelfare val wt myersonFlow postedAlloc := by
  refine ((revenue_le_virtualWelfare (fun _ _ => by norm_num [wt]) isFlow_myersonFlow
    (isBICAndBIR_posted (by norm_num) le_rfl)).2.1).mpr fun i t r hpos => ?_
  fin_cases t <;> rcases r with _ | s <;> try fin_cases s
  all_goals simp [myersonFlow] at hpos ⊢
  all_goals simp [reportUtility, val, postedAlloc, postedPay]

/-- At price `3/2`, revenue `3/4` is below the virtual welfare `1`. -/
example : revenue wt (postedPay (3 / 2)) < virtualWelfare val wt myersonFlow postedAlloc := by
  have h := flowVirtualValue_myersonFlow
  simp only [revenue, virtualWelfare, Fintype.univ_unit, Finset.sum_singleton,
    Fin.sum_univ_two, h]
  norm_num [wt, postedPay, postedAlloc]

/-- The prior with values `1` and `2`, each with probability `1/2`. -/
noncomputable def twoPrior : FiniteValuePrior 1 where
  value := ![1, 2]
  strictMono_value := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; simp
  mass := fun _ => 1 / 2
  mass_pos := fun _ => by norm_num
  sum_mass := by norm_num [Fin.sum_univ_two]

/-- The discrete virtual values of the two-value prior are `0` and `2`. -/
example : twoPrior.rawSlope 0 = 0 ∧ twoPrior.rawSlope 1 = 2 := by
  have h := (isFlow_canonicalFlow twoPrior).2
  rw [← h 0, ← h 1]
  have hc : ({x | 1 ≤ x} : Finset (Fin 2)).card = 1 := by decide
  simp (config := { decide := true }) [flowVirtualValue, canonicalFlow, twoPrior,
    FiniteValuePrior.tailQuantile, Fin.sum_univ_two, hc]
  norm_num

/-- With the feasible allocations in `[0, 1]`, there is an optimal BIC and BIR mechanism, with
revenue `1`, and a flow under which its revenue equals its virtual welfare. -/
example : ∃ (lam : Unit → Fin 2 → Option (Fin 2) → ℝ) (π : Unit → Fin 2 → Unit → ℝ)
    (p : Unit → Fin 2 → ℝ), (∀ i, IsFlow (wt i) (lam i)) ∧ (∀ i, IsBICAndBIR (val i) (π i) (p i)) ∧
      revenue wt p = 1 ∧ revenue wt p = virtualWelfare val wt lam π := by
  obtain ⟨lam, π, p, hlam, ⟨hπ0, hπ1⟩, hM, hopt, heq, -⟩ :=
    exists_isFlow_revenue_eq_virtualWelfare (K := Fin 2) val (f := wt) (fun _ _ => by norm_num [wt])
      (fun k _ t _ => if t = k then 1 else 0) (fun _ => 1) (fun _ => zero_le_one)
      (fun π _ hG i t j => by simpa using hG t)
  refine ⟨lam, π, p, hlam, hM, le_antisymm ?_ ?_, heq⟩
  · -- Myerson's flow bounds the revenue by the high type's allocation, at most `1`.
    have hb := (revenue_le_virtualWelfare (fun _ _ => by norm_num [wt]) isFlow_myersonFlow hM).1
    have hh := hπ1 1
    simp only [Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_two, ↓reduceIte,
      Fin.isValue, one_mul, zero_mul, zero_add,
      show ¬ (0 : Fin 2) = 1 from by decide] at hh
    simp only [virtualWelfare, Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_two,
      flowVirtualValue_myersonFlow] at hb
    norm_num [wt] at hb
    linarith
  · -- The posted price `2` is feasible and has revenue `1`.
    have h := hopt postedAlloc (postedPay 2)
      ⟨fun i t j => by fin_cases t <;> simp [postedAlloc],
        fun k => by fin_cases k <;> simp [postedAlloc]⟩
      (isBICAndBIR_posted (by norm_num) le_rfl)
    simp only [revenue, Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_two] at h ⊢
    norm_num [wt, postedPay] at h ⊢
    linarith

end MathlibExtTest.GameTheory.MechanismDesign.FlowVirtualWelfare
