/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IndependentUniformFiberRefinement
import Mathlib.Tactic

/-! # Independent uniform refinement of a finite seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan compares public-seed joint laws with a product law. The exact gcd criterion is for deterministic recycling after disclosure from a fixed uniform source and is derived here. -/

open MathlibExt.Probability.IndependentUniformFiberRefinement Finset
namespace IndependentUniformFiberRefinementTest
-- Four of six tickets disclose false, the other two true. The ticket parity is a fair
-- hidden bit under both labels. Three independent equiprobable symbols cannot fit a fiber of two.
private def tag (x : Fin 6) := decide (4 ≤ x.val)
example : size tag true = 2 ∧ size tag false = 4 ∧
    (∀ y : Bool, #{x : Fin 6 | tag x=y ∧ x.val%2=1}*2=size tag y) := by decide +kernel
end IndependentUniformFiberRefinementTest
