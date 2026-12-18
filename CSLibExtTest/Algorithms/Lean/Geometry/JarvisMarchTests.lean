/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.JarvisMarch
import Mathlib.Tactic.NormNum

/-!
# Jarvis's march fixtures

The input is the triangle with corners `(0, 0)`, `(4, 0)` and `(0, 4)` plus the interior point
`(1, 1)`, listed with the interior point first. Two corners share the least `y`, so the start uses
the tie-break by least `x`. The march wraps the corners counterclockwise with four orientation
tests and skips the interior point; the correctness theorem then identifies the hull vertices.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Cslib.Algorithms.Lean TimeM

private noncomputable abbrev pts : List (ℝ × ℝ) := [(1, 1), (4, 0), (0, 4), (0, 0)]

-- The triples of a three-vertex cycle.
example (a b c : ℝ × ℝ) : cyclicTriples [a, b, c] = [(a, b, c), (b, c, a), (c, a, b)] := rfl

-- `(0, 0)` and `(4, 0)` are both lowest; the start is the one with least `x`.
example : jarvisStart pts = (0, 0) := by
  norm_num [pts, jarvisStart]

private theorem jarvisMarch_pts_ret : (jarvisMarch pts 4).ret = [(0, 0), (4, 0), (0, 4)] := by
  norm_num [pts, jarvisMarch, jarvisLoop, jarvisNext, jarvisStart, direction, cross]

-- Two tests from the start, then one from each of the other two corners.
example : (jarvisMarch pts 4).time = 4 := by
  norm_num [pts, jarvisMarch, jarvisLoop, jarvisNext, jarvisStart, direction, cross]

-- The theorem applies to this input, and with the computed output it determines the hull
-- vertices: the interior point is not one of them.
example : planarHullVertices pts.toFinset = {(0, 0), (4, 0), (0, 4)} ∧
    (planarHullVertices pts.toFinset).card = 3 := by
  have hnd : pts.Nodup := by norm_num [pts]
  have hcard : pts.toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup hnd]
    rfl
  have hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0 := by
    simp only [pts, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) c (rfl | rfl | rfl | rfl) <;>
      norm_num [direction, cross]
  obtain ⟨-, -, hset, -, hlen, -⟩ := jarvisMarch_correct pts 4 hcard (by norm_num) hnd hgen
  rw [jarvisMarch_pts_ret] at hset hlen
  refine ⟨?_, ?_⟩
  · rw [← hset]
    simp
  · rw [← hlen]
    rfl

end Cslib.Algorithms.Lean.Geometry
