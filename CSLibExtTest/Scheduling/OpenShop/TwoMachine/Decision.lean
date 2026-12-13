/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.OpenShop.TwoMachine.Decision
import Mathlib.Tactic.FinCases

/-! Decision thresholds and the zero-duration boundary for injective starts. -/

namespace Cslib.Scheduling.TwoMachineOpenShop.TestsDecision

open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
example (D : ℕ) : OpenShopSchedulingFeasible (2, [[1,1],[1,1]], D) ↔ 2 ≤ D := by
  rw [Decision.feasible_iff]
  · rfl
  · intro j; fin_cases j <;> exact ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩
example : ¬ OpenShopSchedulingFeasible (2, [[0,0],[0,0]], 0) := by
  rintro ⟨σ,inj,_,_,done⟩
  have z (j : Fin 2) : σ 0 j + taskLength (2, [[0,0],[0,0]], 0) 0 j ≤ 0 := done 0 j
  have e : σ 0 0 = σ 0 1 := by have := z 0; have := z 1; omega
  exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 e)

end Cslib.Scheduling.TwoMachineOpenShop.TestsDecision
