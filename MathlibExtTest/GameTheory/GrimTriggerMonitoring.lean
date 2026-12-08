/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.GrimTriggerMonitoring
import Mathlib.Tactic.FinCases

/-! Examples for `MathlibExt.GameTheory.GrimTriggerMonitoring`.

A monitor that reports nothing, and a monitor that shows only one player's action, cannot
implement grim trigger. The parity monitor separates mutual cooperation from each unilateral
defection but merges it with mutual defection, so it cannot implement grim trigger either.
Merging mutual cooperation with a unilateral defection is therefore sufficient for the
obstruction but not necessary. The one-bit "both cooperated" monitor separates the two witness
histories. Grim trigger keeps defecting after a dirty history even if mutual cooperation
resumes, and the rule "cooperate if some signal reported mutual cooperation" does not implement
grim trigger. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.GrimTriggerMonitoring

open MathlibExt.GameTheory.DiscountedRepeatedGame MathlibExt.GameTheory.GrimTriggerEquilibrium
open MathlibExt.GameTheory.GrimTriggerMonitoring

/-- Joint actions of the prisoner's dilemma. -/
local notation "PDJoint" => Joint (fun _ : Fin 2 => Bool)

/-- A monitor that reports nothing cannot implement grim trigger. -/
theorem blind_not_implements : ¬ ∃ τ : List Unit → PDJoint, Implements (fun _ => ()) τ :=
  not_implements _ 0 rfl

/-- Observing only player `0`'s action cannot implement grim trigger: player `1`'s
unilateral defection is invisible. -/
theorem observeZero_not_implements :
    ¬ ∃ τ : List Bool → PDJoint, Implements (fun b : PDJoint => b 0) τ :=
  not_implements _ 1 rfl

/-- Even for the player who did not defect, no rule on the signals of the one-player monitor
reproduces grim trigger. -/
theorem observeZero_not_exists_signal_rule_eq_grim_zero :
    ¬ ∃ f : List Bool → Bool, ∀ h, f (signals (fun b : PDJoint => b 0) h) = grim h 0 :=
  not_exists_signal_rule_eq_grim _ 1 rfl 0

/-- The parity monitor separates mutual cooperation from each unilateral defection. -/
theorem parity_allCoop_ne (i : Fin 2) :
    (fun b : PDJoint => b 0 != b 1) allCoop ≠
      (fun b : PDJoint => b 0 != b 1) (defectAlone i) := by
  fin_cases i <;> decide

/-- The parity monitor merges mutual cooperation with mutual defection, so it cannot implement
grim trigger, although `not_implements` does not apply to it. -/
theorem parity_not_implements :
    ¬ ∃ τ : List Bool → PDJoint, Implements (fun b : PDJoint => b 0 != b 1) τ := by
  rw [exists_implements_iff]
  intro h
  exact Bool.false_ne_true (congrFun (h (fun _ => false) rfl) 0)

/-- The one-bit signal histories of the two witness histories differ. -/
example (i : Fin 2) :
    signals bothCooperated [allCoop] ≠ signals bothCooperated [defectAlone i] := by
  fin_cases i <;> decide

/-- After a unilateral defection followed by mutual cooperation, grim trigger still defects. -/
example : grim [allCoop, defectAlone 1, allCoop] 0 = false := by
  rw [grim_eq_all]
  rfl

/-- "Cooperate if some public signal reported mutual cooperation" does not implement grim
trigger: it cooperates after a defection followed by mutual cooperation. -/
example : ¬ Implements bothCooperated (fun s _ => s.any id) := fun H => by
  have := H [allCoop, defectAlone 0] 0
  rw [grim_eq_all] at this
  exact Bool.true_eq_false.mp this

end MathlibExtTest.GameTheory.GrimTriggerMonitoring
