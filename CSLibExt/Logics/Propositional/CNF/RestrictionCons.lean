/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Restriction

/-!
# List equations for clause restriction

Restricting a clause removes literals on the assigned variable in either polarity and leaves
all remaining literals in order.
-/

public section

namespace Cslib.Logic.LegacyPL.CNFClause

/-- **Restriction of the empty clause.** Restricting the empty clause by any literal leaves it
empty. -/
@[simp] theorem restrict_nil (literal : Nat × Bool) : restrict literal [] = [] := rfl

/-- **Restriction of a nonempty clause.** Restricting $m :: C$ by $l$ first restricts $C$ by $l$,
then keeps $m$ at the front exactly when the variables of $m$ and $l$ are distinct. -/
@[simp] theorem restrict_cons (literal head : Nat × Bool) (tail : CNFClause) :
    restrict literal (head :: tail) =
      if head.1 = literal.1 then restrict literal tail else head :: restrict literal tail := by
  by_cases h : head.1 = literal.1 <;> simp [restrict, h]

end Cslib.Logic.LegacyPL.CNFClause
