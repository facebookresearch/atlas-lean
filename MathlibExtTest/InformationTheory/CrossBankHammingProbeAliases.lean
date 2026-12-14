/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CrossBankHammingProbeAliases
import Mathlib.Tactic

/-! # Rectangular two-flip distance probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, indexed word agreement, pp. 132–134. Vadhan defines relative Hamming distance. This restricted probe experiment uses unnormalized counts and proves its complete ambiguity condition. -/

namespace CrossBankHammingProbeAliasesTest
open MathlibExt.InformationTheory.CrossBankHammingProbeAliases
example : readout (fun b : Bool ↦ if b then 1 else 0) (fun _ : Unit ↦ 0) true () = 1 := by
  norm_num [readout,Fintype.sum_bool]
end CrossBankHammingProbeAliasesTest
