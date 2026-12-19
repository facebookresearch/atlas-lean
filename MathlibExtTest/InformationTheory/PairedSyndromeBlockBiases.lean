/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedSyndromeBlockBiases
import Mathlib.Tactic

/-! # What a pair of parity syndromes identifies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5, parity checks, pp. 161–162; §3.5.5, independence, pp. 72–73. Vadhan defines binary codes by parity checks and discusses independence. The two-check block-bias fibers are proved here. -/

open MathlibExt.InformationTheory.PairedSyndromeBlockBiases
namespace PairedSyndromeBlockBiasesTest
example : cell (1/2) (1/2) (1/2) 1 1=7/16 := by norm_num [cell]
end PairedSyndromeBlockBiasesTest
