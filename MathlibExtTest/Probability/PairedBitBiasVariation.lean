/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedBitBiasVariation
import Mathlib.Tactic

/-! # Testing uniformity of a pair of extracted bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2 and Lemma 6.3, pp. 168–169. Vadhan defines statistical extraction error and discusses parity. The exact two-output formula below needs no independence or extractor assumptions. -/

open MathlibExt.Probability.PairedBitBiasVariation
namespace PairedBitBiasVariationTest
-- At a point mass each nonconstant parity event differs from uniform by one half;
-- its singleton has discrepancy three quarters. Here the sum-of-biases term wins.
example : variation 1 0 0 0=3/4 := by norm_num [variation]
end PairedBitBiasVariationTest
