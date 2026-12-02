/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TaxationPrinciple
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.Taxation

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.Taxation

private def value (_ : Unit) (v : Bool) : Option Bool → ℝ
  | none => 100
  | some a => if a = v then 3 else 0

private def allocation (b : Unit → Bool) : Option Bool := some (b ())

private def price : Option Bool → ℝ
  | some true => 1
  | _ => 0

private def payment (b : Unit → Bool) (_ : Unit) : ℝ := price (allocation b)

-- The given outcome prices work even though an unavailable outcome has higher utility.
private theorem hasMenus : HasTaxationMenus value allocation payment := by
  intro i others
  cases i
  refine ⟨price, fun v ↦ ⟨rfl, ?_⟩⟩
  rintro _ ⟨w, rfl⟩
  simp only [allocation, reportProfile_self]
  cases v <;> cases w <;> norm_num [value, price]

example (others : OtherReports (fun _ : Unit ↦ Bool) ()) :
    value () true (allocation (reportProfile others true)) -
        price (allocation (reportProfile others true)) < value () true none - price none := by
  norm_num [allocation, value, price]

example : IsDominantStrategyIncentiveCompatible (quasilinearUtility value)
    (fun b ↦ (allocation b, payment b)) :=
  taxationPrinciple_iff.mpr hasMenus

-- Changing the payment while holding the outcome fixed violates truthfulness.
private def reportPayment (b : Unit → Bool) (_ : Unit) : ℝ := if b () then 1 else 0

example : ¬IsDominantStrategyIncentiveCompatible (quasilinearUtility value)
    (fun b ↦ (some true, reportPayment b)) := by
  intro h
  let others : OtherReports (fun _ : Unit ↦ Bool) () :=
    fun j hj ↦ False.elim (hj (Subsingleton.elim j ()))
  have hp := payment_eq_of_outcome_eq h () others false true rfl
  norm_num [reportPayment] at hp

-- With no possible own report, the menu condition does not require any attained outcome.
example : HasTaxationMenus (V := fun _ : Unit ↦ Empty) (A := Empty)
    (fun _ v _ ↦ nomatch v) (fun b ↦ b ()) (fun _ _ ↦ 0) := by
  intro i _
  refine ⟨fun a ↦ Empty.elim a, ?_⟩
  intro v
  exact Empty.elim v

example : reportProfile (V := fun _ : Bool ↦ ℕ) (i := false) (fun _ _ ↦ 7) 2 true = 7 := by
  simp [reportProfile]

end MathlibExtTest.GameTheory.MechanismDesign.Taxation
