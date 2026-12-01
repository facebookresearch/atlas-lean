/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.SpatialDistanceLogic
import Mathlib.Tactic.NormNum

namespace SpatialDistanceLogicTest

open SpatialDistanceLogic
open scoped NNReal

private inductive Point
  | origin
  | near
  | far
  deriving DecidableEq

private noncomputable def distance (x y : Point) : ℝ≥0 :=
  if x = y then 0 else if y = .far then 3 else 1

private noncomputable def space : DistanceSpace Point where
  nonempty := ⟨.origin⟩
  dist := distance
  dist_eq_zero x y := by
    cases x <;> cases y <;> norm_num [distance]

private noncomputable def model : Model Unit Unit Point where
  space := space
  region _ := {.near, .far}
  point _ := .origin

private def region : Term Unit Unit := .var ()

example : Point.origin ∈ (Term.somewhere (.less 3) region).denote model := by
  refine ⟨Point.near, ?_, ?_⟩
  · simp [Term.denote, region, model]
  · norm_num [DistanceTest.Holds, model, space, distance]

example : Point.origin ∈ (Term.somewhere (.greater 1) region).denote model := by
  refine ⟨Point.far, ?_, ?_⟩
  · simp [Term.denote, region, model]
  · norm_num [DistanceTest.Holds, model, space, distance]

-- The two bounds above have witnesses, but no single witness lies in the open annulus.
example : Point.origin ∉ (Term.somewhere (.annulus 1 3 (by decide)) region).denote model := by
  rintro ⟨p, hp, hdist⟩
  have hregion : p = Point.near ∨ p = Point.far := by
    simpa [Term.denote, region, model] using hp
  rcases hregion with rfl | rfl <;> norm_num [DistanceTest.Holds, model, space, distance] at hdist

-- The semantics permits distance spaces that are not metric.
example : ¬ space.IsMetric := by
  intro h
  have he := h.1 Point.origin Point.far
  norm_num [space, distance] at he

end SpatialDistanceLogicTest
