/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.KrullDimension.PlaneCurve

/-! Tests for `MathlibExt.RingTheory.KrullDimension.PlaneCurve`. -/

namespace PlaneCurveKrullDimTest

open MvPolynomial

#check @ringKrullDim_quotient_span_singleton_le_one

/-- The line `y = 0` in the plane over `ℚ` has dimension at most one. -/
example : ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)}) ≤ 1 :=
  ringKrullDim_quotient_span_singleton_le_one (X_ne_zero 1)

end PlaneCurveKrullDimTest
