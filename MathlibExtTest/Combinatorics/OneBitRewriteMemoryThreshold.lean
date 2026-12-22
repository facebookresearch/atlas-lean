/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OneBitRewriteMemoryThreshold
import Mathlib.Tactic

/-! # When a changing one-bit table loses its initial preference

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10, membership data structures and one-bit probes, pp. 126–127. Vadhan asks about one-bit probes in a membership data structure. The sequence of changing lookup workloads, rewrite penalties and sharp memory threshold are proved here. -/

open MathlibExt.Combinatorics.OneBitRewriteMemoryThreshold
namespace OneBitRewriteMemoryThresholdTest
-- A rewrite cost of three limits the advantage passed into the first workload.
example : costs 3 (fun _ ↦ 0) (fun _ ↦ 1) 0 8 1=(0,4) := by norm_num [costs]
end OneBitRewriteMemoryThresholdTest
