/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.PeriodicOrbitRotation

open Function

private def nextPhase (x : Bool × Bool) : Bool := x.1
private def returnPhase (b : Bool) : Bool × Bool := (!b, true)

private theorem atTwo : IsPeriodicPt (returnPhase ∘ nextPhase) 2 (false, true) := by
  change (returnPhase ∘ nextPhase)^[2] (false, true) = (false, true)
  decide

-- Forgetting the hidden bit is not invertible on the ambient state space.
example : ¬ Injective nextPhase := by
  intro inj
  have eq : (false, false) = (false, true) := inj (by rfl)
  cases congrArg Prod.snd eq

-- On the two-cycle, the inverse uses one extra step before returning phases.
example : ((rotatePeriodicPoints nextPhase returnPhase 1).symm
    ⟨false, by change (nextPhase ∘ returnPhase)^[2] false = false; decide⟩).val = (false, true) :=
  rfl

example : ¬ IsPeriodicPt (returnPhase ∘ nextPhase) 1 (false, true) := by
  change (returnPhase ∘ nextPhase)^[1] (false, true) ≠ (false, true)
  decide

example : minimalPeriod (nextPhase ∘ returnPhase) false =
    minimalPeriod (returnPhase ∘ nextPhase) (false, true) :=
  minimalPeriod_comp_rotate nextPhase returnPhase atTwo
