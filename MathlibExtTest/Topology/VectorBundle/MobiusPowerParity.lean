/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.VectorBundle.MobiusPowerParity
import Mathlib.Tactic

noncomputable section
open MobiusLine Complex Topology

-- Test negative winding rather than specializing only to the identity map.
example : ¬ ∃ f : C(Circle, ℂ), ∀ z, f z ∈ line (z ^ (-3 : ℤ)) ∧ f z ≠ 0 :=
  (power_section (-3)).not.mpr (by decide)

example : ∃ e : {p : Circle × ℂ // p.2 ∈ line (p.1 ^ (-4 : ℤ))} ≃ₜ Circle × ℝ,
    ∀ p, (e p).1 = p.val.1 := (power_product (-4)).mpr (by decide)

end
