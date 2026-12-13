/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ExpandingCircles

/-! Tests at the marked point, on remote antipodes and on compact families. -/

noncomputable section
open ExpandingCircles Set Function ContinuousMap
open scoped unitInterval
namespace ExpandingCircleTest

-- On a remote antipode the return map keeps both the direction and the label.
example (n : ℕ) : recover (petal n (-1)) = arm n (-1) := by
  apply recover_far; norm_num [show ((-1 : Circle) : ℂ) - 1 = -2 by simp; ring, norm_neg]

example (n m : ℕ) : project (arm n (-1)) = project (arm m (-1)) ↔ n = m := by
  rw [project_bijective.injective.eq_iff, arm_eq]; simp [Circle.neg_ne_self]

-- The comparison is bijective but has no continuous left inverse, even though
-- `recover` is a left inverse up to a homotopy fixing the vertex.
example : ¬ ∃ r : C(Plane, Wedge), LeftInverse r project := by
  rintro ⟨r, hr⟩; let e := Equiv.ofBijective project project_bijective
  have eq : (e.symm : Plane → Wedge) = r := funext fun x ↦ by
    obtain ⟨y, rfl⟩ := project_bijective.surjective x
    exact (e.symm_apply_apply y).trans (hr y).symm
  have hc : Continuous (e.symm : Plane → Wedge) := by rw [eq]; exact r.continuous
  exact not_homeomorphic ⟨⟨e, project.continuous, hc⟩⟩

-- No arbitrary path is required to visit only finitely many planar circles. After
-- applying the pinching return, one finite set of labels suffices for the entire path.
example (p : C(I, Plane)) : ∃ N : ℕ, ∀ t, recover (p t) = vertex ∨
    ∃ n < N, recover (p t) ∈ range (arm n) := by
  obtain ⟨N, h⟩ := compact_recover (isCompact_range p.continuous)
  exact ⟨N, fun t ↦ h (p t) ⟨t, rfl⟩⟩

end ExpandingCircleTest
