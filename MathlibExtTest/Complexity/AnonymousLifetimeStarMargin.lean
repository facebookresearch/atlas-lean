/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AnonymousLifetimeStarMargin
import Mathlib.Tactic

-- Two independent lifetime tickets keep their identities across the two readings.
-- Count the product of actual surviving-job counts over the 100 ticket pairs.
private def reading (a b c d : ℕ) := ((List.range 10).map fun x =>
  ((List.range 10).map fun y =>
    ((if x<a then 1 else 0)+(if y<b then 1 else 0))*
    ((if x<c then 1 else 0)+(if y<d then 1 else 0))).sum).sum

example : reading 9 6 2 1+3=reading 9 6 1 2 ∧
    reading 5 3 2 1+2=reading 5 3 1 2 ∧ reading 8 5 5 3+6=reading 8 5 3 5 := by decide
