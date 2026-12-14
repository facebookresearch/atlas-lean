/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.VectorBundle.MobiusSignQuotient
import Mathlib.Tactic

noncomputable section
open MobiusLine Complex Topology

-- Over zero offsets the two labels still differ by sign, not by an arbitrary direction.
example (u v : Circle) : parametrization (u, 0) = parametrization (v, 0) ↔ u = v ∨ u = -v := by
  rw [sign_fibers]; simp

end
