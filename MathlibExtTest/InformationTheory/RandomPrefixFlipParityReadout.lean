/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomPrefixFlipParityReadout
import Mathlib.Tactic

/-! # Word readouts after repeated random prefix complements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, binary indexed words and disagreements, pp. 132–134; §2.3.1, independent samples, p. 24. Vadhan discusses relative coordinate disagreement and independent sampling. The prefix-flip observation and its even and odd inversions are proved here. -/

open MathlibExt.InformationTheory.RandomPrefixFlipParityReadout
namespace RandomPrefixFlipParityReadoutTest
example : total (fun _ : Fin 1 ↦ (1:ℝ)) (fun _ ↦ -1) 1= -2/3 := by norm_num [total,Fin.sum_univ_one]
end RandomPrefixFlipParityReadoutTest
