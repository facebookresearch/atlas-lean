/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OrbitQuotient

/-!
# Tests for the metric on the orbit space of an isometric action
-/

@[expose] public section

open Metric MulAction

namespace MathlibExtTest.Topology.MetricSpace.OrbitQuotient

attribute [local instance] MulAction.orbitPseudoMetricSpace AddAction.orbitPseudoMetricSpace

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [PseudoMetricSpace X] [IsIsometricSMul Γ X]

-- The topology of the orbit pseudometric is the quotient topology, definitionally.
example : (inferInstance : TopologicalSpace (orbitRel.Quotient Γ X)) =
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  rfl

-- Points of the same orbit are at distance zero; the distance is bounded by any translate.
example (x : X) (g : Γ) :
    dist (Quotient.mk (orbitRel Γ X) x : orbitRel.Quotient Γ X)
      (Quotient.mk (orbitRel Γ X) (g • x)) = 0 := by
  have : (Quotient.mk (orbitRel Γ X) (g • x) : orbitRel.Quotient Γ X) =
      Quotient.mk (orbitRel Γ X) x := Quotient.sound ⟨g, rfl⟩
  rw [this, dist_self]

example (x y : X) :
    dist (Quotient.mk (orbitRel Γ X) x : orbitRel.Quotient Γ X)
      (Quotient.mk (orbitRel Γ X) y) ≤ dist x y := by
  simpa using dist_mk_le (Γ := Γ) x y 1

-- The quotient map is continuous for the orbit pseudometric (it is `1`-Lipschitz).
example : Continuous (Quotient.mk (orbitRel Γ X) : X → orbitRel.Quotient Γ X) :=
  lipschitzWith_mk.continuous

-- The distance is the infimum over the group, and balls map onto balls.
example (x y : X) :
    dist (Quotient.mk (orbitRel Γ X) x : orbitRel.Quotient Γ X) (Quotient.mk (orbitRel Γ X) y) =
      ⨅ g : Γ, dist x (g • y) :=
  dist_mk_eq_iInf x y

example (x : X) (r : ℝ) :
    (Quotient.mk (orbitRel Γ X) : X → orbitRel.Quotient Γ X) '' ball x r =
      ball (Quotient.mk (orbitRel Γ X) x) r :=
  image_mk_ball x r

-- A properly discontinuous isometric action on a proper metric space: the orbit space is a
-- metric space, proper, complete, and geodesic if `X` is.
example {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]
    [ProperlyDiscontinuousSMul Γ Y] (hY : IsGeodesicSpace Y) :
    letI := metricSpaceOfProperlyDiscontinuous (Γ := Γ) (X := Y)
    CompleteSpace (orbitRel.Quotient Γ Y) ∧ T2Space (orbitRel.Quotient Γ Y) ∧
      IsGeodesicSpace (orbitRel.Quotient Γ Y) := by
  let _ := metricSpaceOfProperlyDiscontinuous (Γ := Γ) (X := Y)
  have := properSpace_of_properlyDiscontinuousSMul (Γ := Γ) (X := Y)
  exact ⟨inferInstance, inferInstance,
    isGeodesicSpace_of_isClosed_orbit isClosed_orbit_of_properlyDiscontinuousSMul hY⟩

-- Completeness lifts from the orbit space when the orbits are discrete: for a finite group
-- acting isometrically on a metric space with a complete orbit space.
example {Y : Type*} [MetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y] [Finite Γ]
    [CompleteSpace (orbitRel.Quotient Γ Y)] : CompleteSpace Y :=
  completeSpace_of_discreteTopology_orbit (Γ := Γ) fun y ↦
    have : Finite (orbit Γ y) := Set.finite_range _ |>.to_subtype
    inferInstance

/-- Translations by the integers act isometrically on `ℝ`. -/
local instance : IsIsometricVAdd (AddSubgroup.zmultiples (1 : ℝ)) ℝ :=
  ⟨fun c ↦ isometry_vadd ℝ (c : ℝ)⟩

-- Additive version: translations by the integers on `ℝ`; `0` and `1` lie in the same orbit.
example :
    letI q : ℝ → AddAction.orbitRel.Quotient (AddSubgroup.zmultiples (1 : ℝ)) ℝ :=
      Quotient.mk (AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ)) ℝ)
    dist (q 0) (q 1) = 0 := by
  rw [AddAction.dist_mk, infDist_zero_of_mem]
  exact ⟨⟨-1, AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples 1)⟩, by norm_num⟩

end MathlibExtTest.Topology.MetricSpace.OrbitQuotient
