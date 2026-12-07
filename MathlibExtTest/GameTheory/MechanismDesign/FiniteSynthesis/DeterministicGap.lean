/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap

/-! # Tests for the deterministic-versus-lottery gap -/

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap

/-- The kernel replays the search at and above the payment-free deterministic optimum. -/
example : table.searchPaymentFree (1 / 2) = true := by decide +kernel

example : table.searchPaymentFree (3 / 4) = false := by decide +kernel

example : table.searchPaymentFree (1 / 2 + 1 / 1000) = false := by decide +kernel

/-- The search's payment-free optimum agrees with the proved one. -/
example : table.optPaymentFree = ((1 / 2 : ℚ) : WithBot ℚ) := by decide +kernel

/-- Without the participation constraint the payment-free deterministic optimum is still `1/2`. -/
example : ({ table with outside := none } : RationalTable Types (Fin 3)).optPaymentFree =
    ((1 / 2 : ℚ) : WithBot ℚ) := by decide +kernel

/-- An outside option of `5/2` for the low type leaves only the payment-free constant `A`, value
`1/2`. -/
example : ({ table with outside := some fun _ t ↦ if t = 0 then 5 / 2 else 0 } :
    RationalTable Types (Fin 3)).optPaymentFree = ((1 / 2 : ℚ) : WithBot ℚ) := by decide +kernel

/-- The lottery's value `3/4` is out of reach of every feasible binary payment-free rule. -/
example (f : Rule Types (Fin 3)) (hb : IsBinary f) (hpf : IsPaymentFree f)
    (hf : Feasible table.allowR table.valueR table.outsideR f) :
    objective prior table.scoreR 0 f < 3 / 4 := by
  simpa [lottery_objective] using (strict_gap 0).2.2 f hb hpf hf

/-- The lottery itself is not binary. -/
example : ¬ IsBinary lottery := fun h ↦ by
  rcases h (prof 1) 0 with h0 | h0 <;> simp [lottery, prof] at h0

example : objective (PostedPrice.pricePrior (1 / 4) (by norm_num) (by norm_num)) 0
    (fun _ _ ↦ 1) PostedPrice.price3 = 3 / 4 := by
  rw [PostedPrice.price3_revenue]
  norm_num

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap
