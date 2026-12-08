/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Matching.TwoAgentIncentives
import CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises
import CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises

/-! # Deferred acceptance on order reports

These tests use complete strict orders as inputs to the mechanism, rather than lists of ranks.
The receiving side's truncation example in `SideChoiceExercises` uses a different report domain.
-/

namespace CSLibExtTest.Algorithms.Lean.Matching.OrderReportIncentives

open Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.GameTheory.Matching.StableMechanism
open CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises (isManOptimalStable_rothX)

/-- On Roth's orders the rule returns `rothX`, not the other stable outcome `rothY`. -/
theorem roth_orderDA : orderDAMechanism 3 rothMenPrefs rothWomenPrefs = rothX :=
  (orderDAMechanism_optimal rothMenPrefs rothWomenPrefs).eq isManOptimalStable_rothX

example : orderDAMechanism 3 rothMenPrefs rothWomenPrefs ≠ rothY := by
  rw [roth_orderDA]
  intro h
  exact (by decide : rothX 0 ≠ rothY 0) (congrArg (fun μ : Equiv.Perm (Fin 3) => μ 0) h)

/-- The proposer's misreport is evaluated using the proposer's true order. -/
example : ¬ (rothMenPrefs 0).lt
    (orderDAMechanism 3 (Function.update rothMenPrefs 0 rothManMisreport) rothWomenPrefs 0)
    (rothX 0) := by
  simpa only [roth_orderDA] using
    (orderDAMechanism_truthful (n := 3) 0 rothMenPrefs rothWomenPrefs rothManMisreport)

section TwoAgents
open CSLibExtTest.Algorithms.Lean.Matching.SideChoiceExercises (applicants programs)

/-- In the complete two-agent market, even the receiving program cannot gain by submitting
another complete order. -/
example (T : MathlibExt.Order.StrictTotalOrder (Fin 2)) :
    ¬ (wprefs programs 0).lt
      ((orderDAMechanism 2 (mprefs applicants) (Function.update (wprefs programs) 0 T)).symm 0)
      ((orderDAMechanism 2 (mprefs applicants) (wprefs programs)).symm 0) :=
  orderDAMechanism_two_strategyProof.2 0 (mprefs applicants) (wprefs programs) T

end TwoAgents

end CSLibExtTest.Algorithms.Lean.Matching.OrderReportIncentives
