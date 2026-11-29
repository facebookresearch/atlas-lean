/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Smooth.PlaneCurve

/-! Tests for `MathlibExt.RingTheory.Smooth.PlaneCurve`. -/

namespace PlaneCurveSmoothTest

open MvPolynomial

#check @isSmoothAt_quotient_span_singleton_of_pderiv_notMem

/-- The smooth locus contains every prime not containing `f_y`. -/
example {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A)
    (q : Ideal (MvPolynomial (Fin 2) A ⧸ Ideal.span {f})) [q.IsPrime]
    (hq : Ideal.Quotient.mk (Ideal.span {f}) (pderiv 1 f) ∉ q) :
    Algebra.IsSmoothAt A q :=
  isSmoothAt_quotient_span_singleton_of_pderiv_notMem f 1 q hq

/-- The affine line `y = 0` over `ℤ`: `f_y = 1`, so it is smooth at every prime. -/
example (q : Ideal (MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) ℤ)}))
    [q.IsPrime] : Algebra.IsSmoothAt ℤ q := by
  refine isSmoothAt_quotient_span_singleton_of_pderiv_notMem _ 1 q ?_
  rw [pderiv_X_self, map_one]
  exact fun h => ‹q.IsPrime›.ne_top ((Ideal.eq_top_iff_one q).mpr h)

end PlaneCurveSmoothTest
