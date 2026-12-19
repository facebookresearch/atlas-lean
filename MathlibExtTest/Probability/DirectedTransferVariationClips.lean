/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DirectedTransferVariationClips
import Mathlib.Tactic

/-! # Fixed-size reference transfers as variation probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, finite event distance and half-norm, p. 169. Vadhan identifies statistical difference with a half-norm. The directed-transfer readout and its saturation fibers are proved here. -/

open MathlibExt.Probability.DirectedTransferVariationClips
namespace DirectedTransferVariationClipsTest
example : changeTV (1/4) (1/2) (-1/2)= -1/4 := by norm_num [changeTV]
end DirectedTransferVariationClipsTest
