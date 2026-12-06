/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.Selection.MedianOfMedians.Events

open Cslib.Algorithms.Lean.TimeM

/-! # Executable tests for metered median-of-medians selection -/

-- Exercise both sides of the small-input cutoff, not just the comparison theorem.
#guard (medianOfMediansEvents (List.range 140).reverse 69).ret == some 69
#guard (medianOfMediansEvents (List.range 141).reverse 70).ret == some 70
#guard (medianOfMediansEvents (List.replicate 141 (5 : Nat)) 70).ret == some 5
#guard (medianOfMediansEvents (List.range 141) 141).ret == none

-- Meter both comparisons and the bookkeeping loops on a nontrivial recursive call.
private def xs : List Nat := (List.range 141).reverse
#guard (medianOfMedians xs 70).time < (medianOfMediansEvents xs 70).time
#guard (medianOfMediansEvents xs 70).time ≤ 3282 * xs.length + 2530
