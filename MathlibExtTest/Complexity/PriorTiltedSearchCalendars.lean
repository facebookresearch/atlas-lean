/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PriorTiltedSearchCalendars
import Mathlib.Tactic

-- Compare the next actual discovery masses and advance the chosen site on
-- a miss. Rescale both masses to integer tickets after each turn. The two
-- physical failure pairs are (1/4,1/2) and (1/16,1/4); prior odds are 2/3
-- and 8/5. No use of log thresholds, floor bins, or the inverse formula.
private def program (x y : ℕ) : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | n+1, a, b => if b≤a then true::program x y n a (x*b) else false::program x y n (y*a) b
private def run (x y u v boost : ℕ) := program x y 18 (u*boost*(x-1)*y) (v*(y-1)*x)

example : run 4 2 2 3 1=run 16 4 8 5 1 ∧ run 4 2 2 3 2=run 16 4 8 5 2 ∧
    run 4 2 2 3 4≠run 16 4 8 5 4 := by decide
