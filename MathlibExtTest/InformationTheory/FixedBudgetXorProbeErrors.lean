/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedBudgetXorProbeErrors
import Mathlib.Tactic

/-! # Fixed-size corruption of a two-probe parity decoder

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6, pp. 272–273. Vadhan asks about smooth decoding under adversarial corruptions. The xor cancellation and exact average over a fixed-size error layer here are special to this decoder, not a generic worst-case guarantee. -/

open MathlibExt.InformationTheory.FixedBudgetXorProbeErrors Finset
namespace FixedBudgetXorProbeErrorsTest
-- Flipping both endpoints of a pair leaves its xor unchanged. Flipping just the
-- true coordinate instead changes the answer, but any repeated probe still cancels.
example : readPair id univ false true=true ∧ readPair id {true} false true=false ∧
    readPair id {true} true true=false := by decide +kernel
end FixedBudgetXorProbeErrorsTest
