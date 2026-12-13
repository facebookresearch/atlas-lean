/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingletonPanelEscapingBudget
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Directly evaluate singleton binomial probabilities. For the *same*
-- prescribed mean four, increasing the cap by one changes the other optimum
-- support size from three to two, rather than gradually raising both sizes.
example :
    let f := fun n : ℕ => (n.choose 1:ℚ)*(2/5)*(3/5)^(n-1)
    let chord := fun (a b j : ℕ) => f a+((j:ℚ)-a)/((b:ℚ)-a)*(f b-f a)
    (∀ j : Fin 12, f j.val≤chord 3 11 j.val ∧ (f j.val=chord 3 11 j.val ↔ j.val=3 ∨ j.val=11)) ∧
      (∀ j : Fin 13, f j.val≤chord 2 12 j.val ∧ (f j.val=chord 2 12 j.val ↔ j.val=2 ∨ j.val=12)) := by
  intro f chord; constructor <;> intro j <;> fin_cases j <;> norm_num [chord,f,Nat.choose]
