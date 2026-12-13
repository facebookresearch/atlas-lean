/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SphereMarkEvaluation
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic

noncomputable section
open Set Metric SphereTracks
open scoped unitInterval

-- In dimension zero the missing connectedness hypothesis is real: a homotopy of the
-- antipode cannot acquire a fixed point, since its evaluation tracks are all constant.
example : ¬∃ g : C(TopCat.sphere.{0} 0, TopCat.sphere.{0} 0),
    (AlgebraicTopology.sphereAntipodalHomeo 0 : C(_, _)).Homotopic g ∧ ∃ x, g x = x := by
  rintro ⟨g, ⟨H⟩, x, hx⟩
  have joined := H.evalAt x
  have eq := joined.source.symm.trans
    (TotallyDisconnectedSpace.eq_of_continuous joined joined.continuous 0 1)
  have e : AlgebraicTopology.sphereAntipodalHomeo 0 x = x := eq.trans (joined.target.trans hx)
  have contra := congrArg AlgebraicTopology.sphereZeroHomeoBool e
  rw [AlgebraicTopology.sphereZeroHomeoBool_antipodal] at contra
  cases h : AlgebraicTopology.sphereZeroHomeoBool x <;> simp [h] at contra

end
