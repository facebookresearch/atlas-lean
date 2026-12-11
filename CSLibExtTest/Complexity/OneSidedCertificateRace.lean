/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.OneSidedCertificateRace
import Mathlib.Tactic

/-! # Asymmetric prices and two equalized miss probabilities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.5, Problem 2.3, p. 41. The finite examples below test the local
race and its optimization; the exercise asks for a complexity-class identity only.
-/

open OneSidedCertificateRace Finset
open scoped BigOperators

private def pick (u : Fin 3) : Bool := decide (u.val < 2)
private def fee (b : Bool) : ℕ := if b then 2 else 5
private def fire (truth label coin : Bool) : Bool := (label == truth) && (!label || coin)

-- True succeeds on half its tapes and false on all its tapes. Pick true twice as often.
-- Either underlying truth then has exactly four misses among six equally likely slot outcomes.
example : ∀ b : Bool, #{w : Fin 3 × Bool | fire b (pick w.1) w.2 = false} = 4 := by decide

-- Independent slots leave precisely 16/36 tapes unanswered on either side. The total charged
-- cost across the 36 tapes is 180, or 5 per run, not 6 for two unconditionally executed trials.
example : ∀ b : Bool, let qs := [pick, pick]
    #{w : Fin 2 → Fin 3 × Bool | (race (fire b) fee qs w).1 = none} = 16 ∧
    (∑ w : Fin 2 → Fin 3 × Bool, (race (fire b) fee qs w).2) = 180 := by decide +kernel

-- Reuse of selector and test coins across the two slots would give 4/6, not (4/6)^2.
example : ∀ b : Bool, #{v : Fin 3 × Bool | (race (fire b) fee [pick, pick] (fun _ => v)).1 = none}
    = 4 := by decide +kernel

-- On a false instance an expensive false certificate comes first; cutoff 4 never runs it,
-- whereas cutoff 5 reports false and pays no later fee. False is a verdict, not exhaustion.
example : let w : Fin 2 → Fin 3 × Bool := fun _ => (2, false)
    race (fire false) fee [pick, pick] w = (some false, 5) ∧
      capped (fire false) fee [pick, pick] w 4 = none ∧
      capped (fire false) fee [pick, pick] w 5 = some false := by decide
