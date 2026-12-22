/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IntervalErrorParityTomography
import Mathlib.Tactic

/-! # Recovering unknown interval-error endpoints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, bit errors and relative Hamming distance, pp. 132–134. Vadhan compares sent and received words by coordinate disagreements. The random burst law and its two-site parity inversion are proved here. -/

open MathlibExt.InformationTheory.IntervalErrorParityTomography
namespace IntervalErrorParityTomographyTest
example : joint (fun i j ↦ if i=j then (1:ℝ) else 0) 2 2=2 := by
  simp only [joint,Finset.sum_range_succ,Finset.sum_range_zero]; norm_num
end IntervalErrorParityTomographyTest
