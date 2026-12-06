/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# `omega` without `Classical.choice`

`omega` proves a conjunction, iff or negated goal, and uses an implication, a negated conjunction,
disjunction or implication, or a double negation, through `Classical.choice`. Every proposition here is decidable linear
arithmetic, so `omega_nc` first splits such goals, introduces negations, rewrites those hypotheses with the
`Decidable` lemmas, and tries to refute the hypotheses (goal `False`) before proving the goal.
-/

namespace FollyCodec

/-- `omega` after the axiom-free preparation described in the module doc. -/
scoped macro (name := omegaNc) "omega_nc" : tactic => `(tactic| (
  (repeat' (first | (intro) | apply And.intro | apply Iff.intro))
  all_goals (
    (try (set_option simprocs false in simp only [Decidable.not_and_iff_not_or_not,
      Decidable.not_not, Decidable.not_imp_iff_and_not, not_or, Decidable.imp_iff_not_or] at *))
    first | (exfalso; omega) | omega | contradiction)))

end FollyCodec
