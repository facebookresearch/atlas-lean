/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LinearStacks

/-!
# Tests for linear stacks and zigzag stacks
-/

open ArcDiagram

/-- Non-vacuity: the arcs `(1, 3)`, `(1, 5)` and `(3, 5)` form a `2`-regular linear stack on
`[5]`; vertex `3` has one arc on each side, so it is not a zigzag stack. -/
example : IsStack 5 {(1, 3), (1, 5), (3, 5)} ∧ IsMRegular 2 {(1, 3), (1, 5), (3, 5)} ∧
    IsLinear 5 {(1, 3), (1, 5), (3, 5)} ∧ ¬ IsZigzagStack 5 {(1, 3), (1, 5), (3, 5)} := by
  decide

/-- The reduction `θ₂` of that stack is `{(1, 2), (1, 4), (3, 4)}`, a `2`-reduced zigzag stack on
`[4]`. -/
example : reduce 2 {(1, 3), (1, 5), (3, 5)} = {(1, 2), (1, 4), (3, 4)} ∧
    IsReducedZigzagStack 2 4 {(1, 2), (1, 4), (3, 4)} := by
  decide

/-- Two crossing arcs do not form a stack. -/
example : ¬ IsStack 4 {(1, 3), (2, 4)} := by
  decide

/-- The arcs `(1, 2)` and `(2, 3)` form a linear stack on `[3]`, but not a zigzag stack: they lie
on both sides of vertex `2`. -/
example : IsStack 3 {(1, 2), (2, 3)} ∧ IsLinear 3 {(1, 2), (2, 3)} ∧
    ¬ IsZigzagStack 3 {(1, 2), (2, 3)} := by
  decide

/-- The numbers of zigzag stacks on `[0], …, [5]` are `1, 1, 2, 6, 20, 70`, as in the table of
Chen, Guo, Sun and Wang (2014), Section 2. -/
example : (List.range 6).map zigzagStackCount = [1, 1, 2, 6, 20, 70] := by
  decide +kernel

/-- An instance of `z_m(n) = r_m(n + m - 1)`: `z₂(4) = r₂(5) = 20`. -/
example : reducedZigzagStackCount 2 4 = 20 ∧ linearStackCount 2 5 = 20 := by
  decide +kernel

/-- The reduction count needs `m ≥ 2`: for `m = 1`, `r₁(3) = 8` while `z₁(3) = 6`. -/
example : linearStackCount 1 3 = 8 ∧ reducedZigzagStackCount 1 3 = 6 := by
  decide
