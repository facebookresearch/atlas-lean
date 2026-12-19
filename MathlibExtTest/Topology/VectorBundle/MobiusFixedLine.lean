/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.VectorBundle.MobiusFixedLine
import Mathlib.Tactic

noncomputable section
open MobiusLine Complex Topology

-- A negative root changes the signed basis, not the underlying real line.
example (z u : Circle) (h : u ^ 2 = z) (r : ℝ) :
    (basisAt (-u) (by simpa using h) r).val = -(basisAt u h r).val := by
  rw [basisAt_apply, basisAt_apply, Circle.coe_neg, smul_neg]

end
