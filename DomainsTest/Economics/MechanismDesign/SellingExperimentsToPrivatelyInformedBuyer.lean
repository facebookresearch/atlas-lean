/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.SellingExperimentsToPrivatelyInformedBuyer
import Mathlib.Tactic

/-!
# Tests for selling experiments to a privately informed buyer

* The model's data are the module's definitions: its value of an experiment is nonnegative, and
  its fully informative experiment has one signal for each state.
* No purchase has net value zero and costs nothing.
* A menu with no experiments earns no revenue.
-/

namespace DomainsTest.Economics.MechanismDesign.SellingExperimentsToPrivatelyInformedBuyer

open MeasureTheory WantedExt.Economics.SellingExperimentsToPrivatelyInformedBuyer

-- The model's value of an experiment is nonnegative.
example (u : Fin 2 → Fin 2 → ℝ) (F : ProbabilityMeasure (Belief 2)) (E : Experiment 2)
    (θ : Belief 2) : 0 ≤ (sellingExperimentsToPrivatelyInformedBuyer 2 2 u F).1.value E θ := by
  rw [(sellingExperimentsToPrivatelyInformedBuyer 2 2 u F).2.2.2.1]
  exact value_nonneg u E θ

-- The model's fully informative experiment has one signal for each state.
example (u : Fin 3 → Fin 2 → ℝ) (F : ProbabilityMeasure (Belief 3)) :
    (sellingExperimentsToPrivatelyInformedBuyer 3 2 u F).1.fullyInformative.K = 3 := by
  rw [(sellingExperimentsToPrivatelyInformedBuyer 3 2 u F).2.1]
  rfl

-- No purchase has net value zero and costs nothing.
example (u : Fin 2 → Fin 2 → ℝ) (M : Menu 2) (θ : Belief 2) : netValue u M θ none = 0 := rfl

example (M : Menu 2) (θ : Belief 2) : paidPrice M (fun _ => none) θ = 0 := rfl

-- The menu with no experiments.
def emptyMenu : Menu 2 := ⟨∅, fun e => e.2.elim⟩

-- A menu with no experiments earns no revenue: every choice rule picks no purchase.
example (u : Fin 2 → Fin 2 → ℝ) (F : ProbabilityMeasure (Belief 2)) :
    menuRevenue u F emptyMenu = 0 := by
  refine le_antisymm (iSup₂_le fun c _ => ?_) zero_le
  have h : paidPrice emptyMenu c = fun _ => 0 := funext fun θ => by
    unfold paidPrice
    rcases c θ with _ | ⟨E, hE⟩
    · rfl
    · exact hE.elim
  simp [revenue, h]

end DomainsTest.Economics.MechanismDesign.SellingExperimentsToPrivatelyInformedBuyer
