/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SignedLagRefreshBudget
import Mathlib.Tactic

/-! # Common refresh capacity from signed autocorrelation modes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds contraction under powers of a regular walk. The universal obstruction and reversible realization from signed lag powers are local. -/

namespace SignedLagRefreshBudgetTest
open Finset

-- A fair reset over the four states is mixed with keeping the mode and either
-- preserving or flipping its mark. The odd correlations cancel, not the even ones.
private def K (s t : Bool × Bool) : ℚ :=
  1/8 + if t = (s.1, if s.1 then s.2 else !s.2) then 1/2 else 0

private def sign (s : Bool × Bool) : ℚ := if s.2 then 1 else -1
private def step (f : Bool × Bool → ℚ) (s : Bool × Bool) := ∑ t, K s t * f t

example : (∑ s, sign s * step sign s / 4) = 0 ∧
    (∑ s, sign s * step (step sign) s / 4) = 1/4 := by
  norm_num [step, K, sign, Fintype.sum_prod_type, Fintype.sum_bool]

end SignedLagRefreshBudgetTest
