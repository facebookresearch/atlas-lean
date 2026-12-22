/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.FewestSettlementTransfers.Payments
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.FewestSettlementTransfers.Payments

/-! A zero-balance intermediary gives a settling script but violates no-overpayment legality. -/

namespace Cslib.Algorithms.Lean.FewestSettlementTransfers.PaymentsTests

private def b (x : Fin 3) : ℤ := if x = 0 then -5 else if x = 1 then 5 else 0
private def detour : List (Payment (Fin 3)) := [⟨0,2,5⟩,⟨2,1,5⟩]

example : (∀ x, run b detour x = 0) ∧ ¬ Legal b detour := by
  constructor
  · decide
  · intro ok; have bound := ok.1.2.2.2; change (5 : ℤ) ≤ 0 at bound; omega

private def check : IO Unit := do
  let block : Finset (Fin 3) := {0,1}
  unless discharge b [block] == [⟨0,1,5⟩] do throw (IO.userError "one direct positive transfer")

#eval check

end Cslib.Algorithms.Lean.FewestSettlementTransfers.PaymentsTests
