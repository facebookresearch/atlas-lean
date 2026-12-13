/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.OpenShop.TwoMachine

/-! Two unit jobs achieve makespan two only by using opposite routes on the two machines. -/

namespace Cslib.Scheduling.TwoMachineOpenShop.TestsSolve

private def ones (_ : Fin 2) := 1
example : horizon ones ones = 2 := by decide
example : (∃ P, Fits ones ones P 2) ∧ ¬ ∃ P, Fits ones ones P 1 := by
  rw [deadline_iff,deadline_iff]; decide
example (P : Plan 2) (v : Fits ones ones P 2) : ¬ ∀ i, P.left i + 1 ≤ P.right i := by
  intro flow; have h0 := flow 0; have h1 := flow 1
  have f0 := (v.2.2.2 0).2; have f1 := (v.2.2.2 1).2
  have sep := v.1 0 1 (by decide); unfold ones at f0 f1 sep; unfold Apart at sep; omega

end Cslib.Scheduling.TwoMachineOpenShop.TestsSolve
