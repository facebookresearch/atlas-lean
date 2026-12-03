/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Algebra.Order.RealOpenUnitInterval

/-!
# The real-line interval homeomorphism at zero

The explicit formula sends zero to the midpoint one half, rather than checking
only target membership or a generic homeomorphism inverse identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

example : (Real.realHomeomorphUnitOpenInterval (0 : ℝ)).val = (1 / 2 : ℝ) := by
  rw [Real.realHomeomorphUnitOpenInterval_apply]
  norm_num
