/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.DiscreteFrechetDP
import Mathlib.Analysis.Normed.Group.Real

/-! Small grid controls for the discrete Fréchet table and its predecessor walk. -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.DiscreteFrechetDP

-- The distances for two copies of `[0, 10]`. A diagonal shortcut would incorrectly give zero.
private def twoPointWeights (i j : ℕ) : ℕ := if i = j then 0 else 10

example : recurrence twoPointWeights 1 1 = 10 := by
  simp only [recurrence]
  decide

example : tableEntry twoPointWeights 2 2 1 1 = some ⟨10, .first⟩ := by decide

-- With a strictly better second-coordinate parent, the tie-breaking direction must not win.
private def preferSecond (i j : ℕ) : ℕ := if i = 0 ∧ j = 1 then 9 else 2

example : tableEntry preferSecond 2 2 1 1 = some ⟨2, .second⟩ := by decide

example : (reconstruct preferSecond 1 1).bottleneck preferSecond = 2 := by
  simp only [reconstruct, traceBack]
  decide

-- On a singleton row, the bottleneck includes the largest interior weight, not just the endpoint.
private def singleRow (_ j : ℕ) : ℕ := if j = 1 then 7 else 3

example : tableEntry singleRow 1 3 0 2 = some ⟨7, .second⟩ := by decide

example : (reconstruct singleRow 0 2).bottleneck singleRow = 7 := by
  simp only [reconstruct, traceBack]
  decide

example : tableEntry singleRow 1 3 0 3 = none := by decide

example : (table singleRow 0 3).size = 0 := by decide

-- Transposing the weights picks the opposite unique predecessor.
example : tableEntry (fun i j => preferSecond j i) 2 2 1 1 = some ⟨2, .first⟩ := by decide

example : (solve preferSecond 1 1).1 = 2 := by decide

-- At real curve endpoints the optimized result agrees with the existing finite-walk definition.
example (p q : Fin 1 → ℝ) : (solve (curveWeight p q) 0 0).1 = discreteFrechet p q :=
  (solve_discreteFrechet p q).1

example (p : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    (solve (curveWeight p q) 1 2).2.bottleneck (curveWeight p q) = discreteFrechet p q :=
  (solve_discreteFrechet p q).2

-- A read outside the rectangle that row-major indexing alone would wrap into the next row.
example : tableEntry preferSecond 2 2 0 2 = none := by decide

-- A single column: its boundary cells store the first-coordinate predecessor.
private def singleColumn (i _ : ℕ) : ℕ := if i = 1 then 7 else 3

example : tableEntry singleColumn 3 1 2 0 = some ⟨7, .first⟩ := by decide

-- The origin stores no predecessor.
example : tableEntry preferSecond 2 2 0 0 = some ⟨2, .origin⟩ := by decide

end Cslib.Algorithms.Lean.Geometry.DiscreteFrechetDP
