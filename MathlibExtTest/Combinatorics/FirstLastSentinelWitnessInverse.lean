/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FirstLastSentinelWitnessInverse
import Mathlib.Tactic

/-! # A sentinel under uncertain priority orientation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, earliest witnesses for assignments, pp. 29–30. Vadhan assigns an input to its earliest satisfying clause. The mixture of forward and reverse priorities and its exceptional fibers are proved here. -/

namespace FirstLastSentinelWitnessInverseTest
open MathlibExt.Combinatorics.FirstLastSentinelWitnessInverse
example (p : Finset Bool → ℝ) (h : p ∅=0) (z : ∑ A,p A=1) : ownership p (2/3) ∅=1/3 := by
  unfold ownership; rw [Finset.sdiff_empty,Finset.powerset_univ,z]
  simp [h]; norm_num
end FirstLastSentinelWitnessInverseTest
