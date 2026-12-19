/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ModularConflictGapHistogram
import Mathlib.Tactic

/-! # Key-gap inventories from modular bucket conflicts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, key collisions at hash addresses, pp. 66–67. Vadhan discusses address collisions. The changing modulus, gap inversion and six-key ambiguity are proved here. -/

open MathlibExt.Combinatorics.ModularConflictGapHistogram
namespace ModularConflictGapHistogramTest
example : conflicts 4 (fun d ↦ (d:ℝ)) 2=6 := by norm_num [conflicts,Finset.sum_range_succ]
end ModularConflictGapHistogramTest
