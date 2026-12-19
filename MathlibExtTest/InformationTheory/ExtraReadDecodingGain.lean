/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExtraReadDecodingGain
import Mathlib.Tactic

/-! # Marginal decoding value of a noisy bit read

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, stochastic errors and decoding, pp. 132–134. Vadhan distinguishes stochastic errors and worst-case decoding. This finite Bayes decision calculation assumes conditional crossover probabilities rather than a Hamming-radius guarantee. -/

open MathlibExt.InformationTheory.ExtraReadDecodingGain
namespace ExtraReadDecodingGainTest
-- With old 4:1 odds, a crossover probability of 1/4 cannot change the best decision.
-- Trusting the old zero in both read cells therefore still has total error one.
example : cost 3 (1/4) false + cost 1 (3/4) false = 1 := by norm_num [cost]
end ExtraReadDecodingGainTest
