/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.Combinatorics.Enumerative.NoncrossingPruning

/-! # Boundary checks for saturation, parallel pruning and the counting law -/

open NoncrossingPruning

namespace NoncrossingPruningTest

private def dot : Diagram := .point .nil
private def singleArc : Diagram := .arc dot .nil
private def leaf : Forest := .node .nil .nil
private def fork : Forest := .node (.node .nil leaf) .nil

-- A pair must skip at least one position. Two adjacent free positions may remain,
-- but two exterior free positions separated by an entire arc could enclose that arc.
example : (Diagram.arc .nil .nil).saturated = false := rfl
example : (Diagram.point dot).saturated = true := rfl
example : (Diagram.point (.point dot)).saturated = false := rfl
example : (Diagram.point (.arc dot dot)).saturated = false := rfl
-- An exterior point and a free point inside an arc cannot be joined without crossing.
example : (Diagram.point singleArc).saturated = true := rfl
example : (Diagram.arc (.point (.point dot)) .nil).saturated = false := rfl

-- Point erasure precedes pruning. Even a long chain takes just one round;
-- two sibling leaves are also removed in one round, but their parent survives it.
example : (Diagram.arc (.point singleArc) .nil).erase = .node leaf .nil := rfl
example : (Diagram.point dot).erase.order = 0 := by simp [dot, Diagram.erase]
example : (Forest.node (.node leaf .nil) .nil).order = 1 := by decide +kernel
example : (Forest.node .nil leaf).order = 1 := by decide +kernel
example : fork.prune = leaf := rfl
example : fork.order = 2 := by decide +kernel
-- In a chain above a fork, the upper unary vertices must survive the first round too.
example : (Forest.node fork .nil).prune = .node leaf .nil := rfl

-- The empty family member is useful for recursion but not in the positive-length series.
example : family 0 = {Diagram.nil} := by decide +kernel
example : PowerSeries.coeff 0 series = 0 := coeff_series_zero
example : (List.range 8).map (fun i => (family (i + 1)).card) =
    [1, 1, 1, 3, 5, 8, 18, 36] := by decide +kernel

-- At length eight the first fork occurs. Only the arc surrounding two smallest
-- arcs has order two; the other 35 diagrams have order one.
example : countAtLeast 8 1 = 36 ∧ countAtLeast 8 2 = 1 ∧ countAtLeast 8 3 = 0 := by
  decide +kernel
example : meanOrder 8 = 37 / 36 := by
  have h : (∑ d ∈ family 8, d.erase.order : ℕ) = 37 := by decide +kernel
  have hc : (family 8).card = 36 := by decide +kernel
  simp [meanOrder, h, hc]

-- The tail event is inclusive: order and mean both vanish at length one.
example : deviation 1 0 = 1 := deviation_zero 1
example : deviation 1 1 = 0 := by
  have hf : family 1 = {dot} := by decide +kernel
  have hm : meanOrder 1 = 0 := by simp [meanOrder, hf, dot, Diagram.erase]
  simp [deviation, hf, hm, dot, Diagram.erase]

end NoncrossingPruningTest
