/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.PropertyT.FinitePlanePingPong

@[expose] public section

/-!
# Tests for the ping-pong lemma on the finite plane

The region near the origin, the two transvections of `ZMod 7 × ZMod 7`, and the displacement of a
function under an inverse permutation.
-/

open MathlibExt.GroupTheory.PropertyT

namespace MathlibExtTest.GroupTheory.PropertyT.FinitePlanePingPong

/-- `(1, -1)` is near the origin of `ZMod 7 × ZMod 7`: `|4 · 1| < 7`. -/
example : IsNearOrigin ((1, 6) : ZMod 7 × ZMod 7) := by
  decide

/-- `(2, 0)` is not: `4 · 2 = 8 ≥ 7`. -/
example : ¬ IsNearOrigin ((2, 0) : ZMod 7 × ZMod 7) := by
  decide

/-- The first transvection acts by `(x, y) ↦ (x + y, y)`. -/
example : planeTransvecFst ((1, 6) : ZMod 7 × ZMod 7) = (0, 6) := by
  decide

/-- The second transvection acts by `(x, y) ↦ (x, y + x)`. -/
example : planeTransvecSnd ((1, 6) : ZMod 7 × ZMod 7) = (1, 0) := by
  decide

/-- The displacement of a function under the inverse of a transvection equals its displacement
under the transvection. -/
example (b : ZMod 7 × ZMod 7 → ℝ) :
    ∑ ξ, |b (planeTransvecFst.symm ξ) - b ξ| = ∑ ξ, |b (planeTransvecFst ξ) - b ξ| :=
  planeTransvecFst.sum_abs_comp_symm_sub b

end MathlibExtTest.GroupTheory.PropertyT.FinitePlanePingPong

end
