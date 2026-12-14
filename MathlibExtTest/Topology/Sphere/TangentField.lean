/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.TangentField

/-! # Boundary cases for tangent fields on the sphere -/

open AlgebraicTopology

-- On the two-point sphere every continuous tangent field has a zero.
example (v : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, EuclideanSpace ℝ (Fin 1)))
    (ht : ∀ x, inner ℝ (v x) (x : EuclideanSpace ℝ (Fin 1)) = 0) : ∃ x, v x = 0 := by
  by_contra! hn
  have ho := (exists_nonvanishing_tangentField_sphere_iff_odd 0).mp
    ⟨v, fun x => ⟨ht x, hn x⟩⟩
  exact Nat.not_odd_zero ho

-- On the circle the positive direction supplies a continuous field, not just pointwise choices.
example : let E := EuclideanSpace ℝ (Fin 2)
    ∃ v : C(Metric.sphere (0 : E) 1, E), ∀ x, inner ℝ (v x) (x : E) = 0 ∧ v x ≠ 0 :=
  (exists_nonvanishing_tangentField_sphere_iff_odd 1).mpr odd_one
