/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrderedIntervalRounding
import Mathlib.Tactic

/-! # Ordered cut tests and interval tests can prefer different seed tables

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §6.1.1, Definition 6.2, p. 169, permits arbitrary test events. The example below compares two narrower classes and an interval-optimal rounding. -/

open ProbabilityTheory.OrderedIntervalRounding
namespace OrderedIntervalRoundingTest

-- Masses are 4/10, 2/10, 4/10. With only one seed a table chooses one point.
private def C : Fin 4 → ℤ := ![0,4,6,10]
private def atPoint (x : Fin 3) (_ : Fin 1) := x

-- Nearest rounding puts the point in the middle. It incurs at most 4/10 on each prefix,
-- but its error on the singleton middle interval is 8/10. An endpoint costs only 6/10
-- in the worst interval, even though it makes one prefix worse.
example : counts (atPoint 1) = rounded C 1 10 5 ∧ counts (atPoint 2) = rounded C 1 10 0 ∧
    (∀ j, |10*counts (atPoint 1) j-C j| ≤ 4) ∧ |10*counts (atPoint 2) 2-C 2| = 6 ∧
    loss C (counts (atPoint 1)) 1 10 = 8 ∧ loss C (counts (atPoint 2)) 1 10 = 6 := by decide +kernel

-- This is a global optimum: the shifted residues have no gap larger than four.
example : gap C 1 10 0 = 4 ∧ (∀ a : Fin 10, gap C 1 10 a.val ≤ 4) ∧
    ∀ G : Fin 1 → Fin 3, 6 ≤ loss C (counts G) 1 10 := by decide +kernel

-- Five seeds permit masses 2/5, 1/5, 2/5 exactly, even though ten was the supplied
-- denominator. The divisibility criterion concerns cumulative numerators, not D alone.
example : ∃ G : Fin 5 → Fin 3, loss C (counts G) 5 10 = 0 := by
  apply (exact_iff C (by decide +kernel) (by decide) (by decide) (by decide)).mpr
  decide +kernel

end OrderedIntervalRoundingTest
