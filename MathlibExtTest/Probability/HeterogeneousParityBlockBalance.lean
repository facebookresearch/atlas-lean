/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HeterogeneousParityBlockBalance
import Mathlib.Tactic

/-! # Balancing heterogeneous block-parity errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, block parity extractor in Proposition 6.5, p. 170; §6.1.2, Definition 6.7, p. 171. Vadhan divides independent bits into comparable lengths under a common bias bound. The collision objective and partition rule here use the actual individual biases; this is not an exact variation-distance formula. -/

open MathlibExt.Probability.HeterogeneousParityBlockBalance
namespace HeterogeneousParityBlockBalanceTest
-- A deterministic zero and a fair bit together have fair parity. Splitting half-bias
-- bits into blocks of different sizes need not have this zero collision excess.
example : parity [0,1/2]=(1/2,1/2) ∧ parity [1/4,1/4]=(5/8,3/8) := by norm_num [parity]
end HeterogeneousParityBlockBalanceTest
