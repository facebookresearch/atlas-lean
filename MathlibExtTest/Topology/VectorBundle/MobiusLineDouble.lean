/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.VectorBundle.MobiusLineDouble
import Mathlib.Tactic

noncomputable section
open MobiusLine Complex Topology

-- Applying the coordinate chart and its inverse recovers each original vector, not just the sum.
example (z : Circle) (v w : line z) :
    (doubleFiber z).symm (v.val + I * w.val) = (v, w) := by
  rw [← doubleFiber_apply, ContinuousLinearEquiv.symm_apply_apply]

end
