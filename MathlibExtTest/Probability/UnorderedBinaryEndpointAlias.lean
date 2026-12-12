/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnorderedBinaryEndpointAlias
import Mathlib.Tactic

/-! # A nonstationary unordered endpoint alias

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes directed transition probabilities. The unordered-pair experiment and the second fit with its admissibility interval are derived here. -/

namespace UnorderedBinaryEndpointAliasTest
open MathlibExt.Probability.UnorderedBinaryEndpointAlias

example : panel (2/3) (1/4) (1/2) = panel (5/12) 1 (1/2) := by norm_num [panel]

end UnorderedBinaryEndpointAliasTest
