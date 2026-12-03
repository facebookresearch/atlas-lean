/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MinkowskiConvexPolygons
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Oriented polygon boundaries, angular merges and Minkowski maximizers -/

open scoped Pointwise
open Cslib.Algorithms.Lean.Geometry Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons

private def square : TangentPolygon ℚ 4 := #v[(0, 0), (2, 0), (2, 2), (0, 2)]
private def clockwiseSquare : TangentPolygon ℚ 4 := #v[(0, 0), (0, 2), (2, 2), (2, 0)]

example : Counterclockwise square := by
  refine ⟨?_, 0, 2, ?_⟩
  · simp only [TangentPolygon.IsCyclicConvex, Function.Injective]
    decide +kernel
  · decide +kernel

-- The same vertices listed in the opposite order are not valid oriented input.
example : ¬ Counterclockwise clockwiseSquare := by
  rintro ⟨_, i, j, h⟩
  have h' : ∀ i j : Fin 4, ¬ direction clockwiseSquare[i] clockwiseSquare[finRotate 4 i]
      clockwiseSquare[j] < 0 := by decide +kernel
  exact h' i j h

-- In particular the last vector closes the polygon, and the first is not reversed.
example : edgeVectors square = [(2, 0), (0, 2), (-2, 0), (0, -2)] := by decide +kernel

private def east : ℚ × ℚ := (1, 0)
private def north : ℚ × ℚ := (0, 1)
private def west : ℚ × ℚ := (-1, 0)
private def south : ℚ × ℚ := (0, -1)

example : Earlier east north ∧ Earlier north west ∧ Earlier west south ∧
    ¬ Earlier south east ∧ ¬ Earlier east east := by
  norm_num [Earlier, upper, cross, east, north, west, south]

-- The determinant also vanishes for opposite directions, but those are not a tie.
example : ¬ CoDirected east west := by
  rintro ⟨_, r, hr, heq⟩
  have hx : (-1 : ℚ) = r * 1 := congrArg Prod.fst heq
  linarith

example : CoDirected east ((3, 0) : ℚ × ℚ) := by
  exact ⟨by decide +kernel, 3, by decide, by decide +kernel⟩

-- Take a left head, then a right head, then combine the two westward heads.
example : Merges [east, west] [north, west] [east, north, west + west] := by
  refine .left ?_ (.right ?_ (.both ?_ (.leftDone [])))
  · unfold Earlier upper; decide +kernel
  · unfold Earlier upper; decide +kernel
  · exact ⟨by decide +kernel, 1, by decide, by decide +kernel⟩

-- The two input cycles and the output start at three different rays.
example : CyclicEdgeMerge [north, west, south, east] [west, south, east, north]
    [south + south, east + east, north + north, west + west] := by
  have hs : [east, north, west, south].Pairwise Earlier := by
    norm_num [List.pairwise_cons, Earlier, upper, cross, east, north, west, south]
  have same (v : ℚ × ℚ) (hv : v ≠ 0) : CoDirected v v :=
    ⟨hv, 1, by decide, (one_smul ℚ v).symm⟩
  refine ⟨[east, north, west, south], [east, north, west, south],
    [east + east, north + north, west + west, south + south],
    ⟨1, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ⟨3, by decide +kernel⟩, hs, hs, ?_⟩
  exact .both (same east (by decide +kernel)) (.both (same north (by decide +kernel))
    (.both (same west (by decide +kernel)) (.both (same south (by decide +kernel)) (.leftDone []))))

private noncomputable def inputA : TangentPolygon ℝ 2 := #v[(1, 2), (3, 4)]
private noncomputable def inputB : TangentPolygon ℝ 1 := #v[(5, 6)]

-- Both scalars from the last vertex of the first input and the first of the second.
example : coordinates inputA inputB 2 = 3 ∧ coordinates inputA inputB 3 = 4 ∧
    coordinates inputA inputB 4 = 5 ∧ coordinates inputA inputB 5 = 6 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private def lineAtOne : Set (ℝ × ℝ) := {p | p.1 = 1}
private noncomputable def horizontal : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

private theorem tied (y : ℝ) : (1, y) ∈ horizontal.toExposed lineAtOne := by
  refine ⟨rfl, ?_⟩
  intro p hp
  change p.1 = 1 at hp
  change p.1 ≤ 1
  exact hp.le

-- A whole line ties in this direction, not just one selected maximizing point.
example (y z : ℝ) : (1, y) + (1, z) ∈ horizontal.toExposed (lineAtOne + lineAtOne) := by
  rw [toExposed_add]
  exact Set.mem_add.mpr ⟨(1, y), tied y, (1, z), tied z, rfl⟩
