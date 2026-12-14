/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SerialPairClockForest
import Mathlib.Tactic

-- Count two sequential successes from raw tickets, splitting the preceding
-- failures between the two services. The experiment sums actual schedules;
-- it does not use residues or a matrix inverse.
private def row (i j k : ℕ) :=
  let x := #[480,375,340,312,270,60][i]!; let y := #[480,375,340,312,270,60][j]!
  (600-x)*(600-y)*((List.range (k+1)).map fun h => x^h*y^(k-h)).sum
private def loop (step k : ℕ) := ((List.range 6).map fun i => row i ((i+step)%6) k).sum

example : (List.range 9).all (fun k => loop 1 k==loop 2 k)=true ∧
    row 0 1 0+row 2 3 0 ≠ row 0 2 0+row 1 3 0 := by decide
