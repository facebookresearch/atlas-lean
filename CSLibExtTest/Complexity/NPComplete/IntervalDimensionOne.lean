/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalDimensionOne
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation

namespace IntervalDimensionOneTest
open SimpleGraph SimpleGraph.FishburnIntervalOrders Finset
open MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition

private def lo : Fin 5 → ℕ := ![0, 0, 1, 2, 1]
private def hi : Fin 5 → ℕ := ![0, 1, 2, 2, 1]
private def pos (x y : Fin 5) := hi x < lo y
private instance : DecidableRel pos := fun x y => inferInstanceAs (Decidable (hi x < lo y))
private instance : IsStrictOrder (Fin 5) pos where
  irrefl := by decide +kernel
  trans := by decide +kernel
example : HasIntervalDimensionAtMost pos 1 :=
  (dimension_one_iff pos).mpr ((forbidden_empty pos).mp (by decide +kernel))

private abbrev claw := starGraph (0 : Fin 4)
private instance : DecidableRel claw.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x = 0 ∨ y = 0)))
example : IsCocomparabilityGraphOfIntervalDimensionAtMost claw 1 :=
  (graph_dimension_one claw).mpr ((recognize_iff claw).mp (by decide +kernel))

end IntervalDimensionOneTest
