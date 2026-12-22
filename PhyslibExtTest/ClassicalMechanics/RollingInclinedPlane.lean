/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.ClassicalMechanics.RollingInclinedPlane

/-!
# Tests for `PhyslibExt.ClassicalMechanics.RollingInclinedPlane`

Any motion satisfying the rolling hypotheses has the predicted acceleration at time zero.
-/

namespace PhyslibExtTest.ClassicalMechanics.RollingInclinedPlane

open WantedExt.Physics

example (m R I g α : ℝ) (hm : 0 < m) (hR : 0 < R) (hI : 0 ≤ I) (hg : 0 < g) (hα : 0 < α)
    (hα_lt : α < Real.pi / 2) (s v ω a β f : ℝ → ℝ)
    (hs : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (v t) t) (hv : ∀ t : ℝ, 0 ≤ t → HasDerivAt v (a t) t)
    (hω : ∀ t : ℝ, 0 ≤ t → HasDerivAt ω (β t) t)
    (hRolling : ∀ t : ℝ, 0 ≤ t → v t - R * ω t = 0)
    (hForce : ∀ t : ℝ, 0 ≤ t → m * a t = m * g * Real.sin α - f t)
    (hTorque : ∀ t : ℝ, 0 ≤ t → I * β t = R * f t) :
    a 0 = g * Real.sin α / (1 + I / (m * R ^ 2)) :=
  ((rolling_without_slipping_inclined_plane m R I g α hm hR hI hg hα hα_lt s v ω a β f hs hv hω
    hRolling hForce hTorque).1 0 le_rfl).1

#print axioms rolling_without_slipping_inclined_plane

end PhyslibExtTest.ClassicalMechanics.RollingInclinedPlane
