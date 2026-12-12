/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.OpenLemniscate

/-! # Tests for open lemniscates of complex polynomials -/

namespace MathlibExtTest.Analysis.OpenLemniscate

open MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted

/-- Membership in the open lemniscate is the bound `|f(z)| < 1`. -/
example (f : Polynomial ℂ) (z : ℂ) : z ∈ lemniscate f ↔ ‖f.eval z‖ < 1 := Iff.rfl

/-- The origin lies in the open lemniscate of `z`. -/
example : (0 : ℂ) ∈ lemniscate Polynomial.X := by
  simp [lemniscate]

/-- The point `1` lies on the boundary, not in the open lemniscate of `z`. -/
example : (1 : ℂ) ∉ lemniscate Polynomial.X := by
  simp [lemniscate]

end MathlibExtTest.Analysis.OpenLemniscate
