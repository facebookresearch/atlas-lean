/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.KourovkaProblem2143SolvableElementOrdersWanted

namespace MathlibExt.Algebra.KourovkaProblem2143SolvableElementOrdersWanted

/-- The statement is proved and available under its name. -/
example : ¬ conjecture := conjecture_refuted

/-- `A₅` has `60` elements, of which `45`, `40` and `36` satisfy `a ^ 15 = 1`, `a ^ 10 = 1` and
`a ^ 6 = 1`. -/
example : Fintype.card A5 = 60 ∧ Fintype.card {a : A5 // a ^ 15 = 1} = 45 ∧
    Fintype.card {a : A5 // a ^ 10 = 1} = 40 ∧ Fintype.card {a : A5 // a ^ 6 = 1} = 36 :=
  ⟨by rw [card_alternatingGroup, Fintype.card_fin]; decide, cnt15, cnt10, cnt6⟩

/-- At least half of the elements of `A₅ ^ 5` have order exactly `30`. -/
example : Nat.card (Fin 5 → A5) ≤ 2 * Nat.card { g : Fin 5 → A5 // orderOf g = 30 } :=
  power_many_order_30

/-- But `A₅ ^ 5` is not solvable. -/
example : ¬ Group.IsSolvable (Fin 5 → A5) := power_not_solvable

end MathlibExt.Algebra.KourovkaProblem2143SolvableElementOrdersWanted
