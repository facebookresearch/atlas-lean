/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.ObjectiveTable
meta import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.ObjectiveTable
import Mathlib.Tactic.FinCases

/-!
# Tests for the table-read generalized-welfare mechanism

Utilities `(0, 1)` and `(0, 3)`; the objective table `(2, 1)`, `(2, 3)` is `u + (2, 0)`.
The table `(2, 2)`, `(2, 5)` is not of the form `u + v`.
-/

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.ObjectiveTable

open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare

/-- On the promise, threshold `5 / 2`. -/
def J : GInstance ℚ 2 1 :=
  ⟨![![0, 1], ![0, 3]], ![![2, 1], ![2, 3]], ![1 / 2, 1 / 2], 5 / 2⟩

/-- Off the promise. -/
def Jbad : GInstance ℚ 2 1 :=
  ⟨![![0, 1], ![0, 3]], ![![2, 2], ![2, 5]], ![1 / 2, 1 / 2], 0⟩

theorem J_gw : IsGeneralizedWelfare J.u J.g :=
  (checkGeneralizedWelfare_iff _ _ 0).mp (by decide +kernel)

theorem J_prior : ∀ θ, 0 ≤ J.prior θ := by
  intro θ; fin_cases θ <;> decide +kernel

#guard gDecide J 0
#guard gDecide J 0 == samdDecideG J 0
#guard !gDecide Jbad 0
#guard !gDecide { J with threshold := 3 } 0

/-- Row-local transfers `g - u` at the chosen entries: `2` and `0`, the silent values. -/
example : (gMechanism J).pay 0 = 2 ∧ (gMechanism J).pay 1 = 0 := by decide +kernel

/-- Under the promise the table-read mechanism is the mechanism of Theorem 3. -/
example : gMechanism J = mechanism (J.toInstance 1) := gMechanism_eq_mechanism J 1 J_gw

example : IsNonmanipulable J.u (gMechanism J) := gMechanism_isNonmanipulable J J_gw 0

example : gDecide J 0 = true ↔ IsGeneralizedWelfare J.u J.g ∧ J.SAMDYes :=
  gDecide_eq_true_iff J 0 J_prior

/-- Off the promise the row-local transfer is manipulable: type `0` gets `0 + 2` truthfully
and `1 + 2` by reporting type `1`. -/
example : ¬ IsNonmanipulable Jbad.u (gMechanism Jbad) := by
  intro h
  have := h 0 1
  revert this
  decide +kernel

/-- Optimality for the supplied table holds off the promise too. -/
example (o : Fin 2 → Fin 2) :
    expectedValue Jbad.prior Jbad.g o ≤ expectedValue Jbad.prior Jbad.g (gChosen Jbad) :=
  expectedValue_le_gChosen Jbad (by intro θ; fin_cases θ <;> decide +kernel) o

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.ObjectiveTable
