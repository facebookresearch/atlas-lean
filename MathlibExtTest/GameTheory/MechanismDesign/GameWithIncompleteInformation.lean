/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GameWithIncompleteInformation

/-!
# Tests for games with strict incomplete information

* The payoff of the game at a type profile is the utility of the outcome and payments, by
  definition.
* A two-player coordination game, given as the instance with outcomes the action profiles, no
  payments and utilities that ignore types, has an ex-post Nash equilibrium (both play `true`)
  that is not a dominant-strategy profile: against `false`, playing `true` loses.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.GameWithIncompleteInformation

open MathlibExt.GameTheory MathlibExt.GameTheory.MechanismDesign WantedExt.GameTheory

/-- Coordination utilities: `1` when both players choose the same action, `0` otherwise; the
type and the payments are ignored. -/
noncomputable def coordination (_ : Fin 2) (_ : Unit) (o : (Fin 2 → Bool) × (Fin 2 → ℝ)) : ℝ :=
  if o.1 0 = o.1 1 then 1 else 0

-- The payoff of the game at a type profile is the utility of the mechanism's outcome.
example (t : Fin 2 → Unit) (i : Fin 2) (x : Fin 2 → Bool) :
    ((gameWithIncompleteInformation (Fin 2) (fun _ => Unit) (fun _ => Bool) (Fin 2 → Bool)
      coordination id (fun _ _ => 0)).1 t).payoff i x =
      coordination i (t i) (x, fun _ => 0) :=
  rfl

-- Both players playing `true` is an ex-post Nash equilibrium of the coordination game.
example : IsExPostNash coordination (indirectMechanism id (fun _ _ => (0 : ℝ)))
    (fun (_ : Fin 2) (_ : Unit) => true) := by
  rw [isExPostNash_iff]
  intro θ i a
  have hle : ∀ o, coordination i (θ i) o ≤ 1 := fun o => by
    unfold coordination
    split_ifs <;> norm_num
  have heq : coordination i (θ i)
      (indirectMechanism id (fun _ _ => (0 : ℝ)) fun _ => true) = 1 := by
    unfold coordination
    exact ite_eq_left rfl
  rw [heq]
  exact hle _

-- It is not a dominant-strategy profile: against `false`, playing `true` gives `0 < 1`.
example : ¬ IsDominantStrategyProfile coordination (indirectMechanism id (fun _ _ => (0 : ℝ)))
    (fun (_ : Fin 2) (_ : Unit) => true) := by
  rw [((gameWithIncompleteInformation (Fin 2) (fun _ => Unit) (fun _ => Bool) (Fin 2 → Bool)
    coordination id (fun _ _ => 0)).2.2.1 _)]
  intro h
  have := h 0 () (fun _ => false) false
  simp [coordination, indirectMechanism, Function.update] at this
  norm_num at this

end MathlibExtTest.GameTheory.MechanismDesign.GameWithIncompleteInformation
