/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoFeedRepeatSuppression
import Mathlib.Tactic

-- Enumerate ordered pairs of consecutive ticket labels and the filter's own
-- tickets: a change always emits, a repeat emits on the nonsuppression tickets.
private def emitted (w : List ℕ) (cut all label : ℕ) := ((List.range 4).map fun i =>
  w[i]!*w[label]!*(if i=label then all-cut else all)).sum
private def same (w v : List ℕ) (c d C D : ℕ) := let W := (List.range 4).map (emitted w c d)
  let V := (List.range 4).map (emitted v C D)
  (List.range 4).all fun i => W[i]!*V.sum==V[i]!*W.sum

example : same [27,11,11,11] [3,1,1,1] 300 487 6 7=true ∧
  same [27,11,11,11] [3,1,1,1] 60 137 3 4=true := by decide
