/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivateBitMixerObstructions
import Mathlib.Tactic

/-! # Private mixing of two bit rules across a source family

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. Vadhan defines statistical extraction error and seeded extraction. The private selector is sampled independently and not revealed; the finite simultaneous bias certificate is not a strong extractor assertion. -/

open MathlibExt.Probability.PrivateBitMixerObstructions
namespace PrivateBitMixerObstructionsTest
-- Two opposite sources swap the output rules' signed biases. Equal-weight mixing
-- removes both biases without requiring the rules to be individually fair.
example : bias (1/4) (-1/4) (1/2)=0 ∧ bias (-1/4) (1/4) (1/2)=0 := by norm_num [bias]
end PrivateBitMixerObstructionsTest
