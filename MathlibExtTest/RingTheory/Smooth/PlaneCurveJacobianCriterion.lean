/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Smooth.PlaneCurveJacobianCriterion

/-! Tests for `MathlibExt.RingTheory.Smooth.PlaneCurveJacobianCriterion`. -/

namespace PlaneCurveJacobianCriterionTest

#check @MvPolynomial.planeCurve_jacobian_criterion

/-- Item 2 of the criterion, for the derivative in `y`. -/
example {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A)
    (q : Ideal (MvPolynomial (Fin 2) A ⧸ Ideal.span {f})) [q.IsPrime]
    (h : Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv 1 f) ∉ q) :
    Algebra.IsSmoothAt A q :=
  (MvPolynomial.planeCurve_jacobian_criterion.{0, 0}.1 A f).2.1 1 q h

/-- Item 3 of the criterion. -/
example {k : Type} [Field k] (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) ≤ 1 :=
  (MvPolynomial.planeCurve_jacobian_criterion.{0, 0}.2 k f hf).1

/-- Item 6 of the criterion, the converse at every prime. -/
example {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A)
    (hf : ∀ (P : Ideal A) [P.IsPrime], MvPolynomial.map (algebraMap A P.ResidueField) f ≠ 0)
    (q : Ideal (MvPolynomial (Fin 2) A ⧸ Ideal.span {f})) [q.IsPrime] [Algebra.IsSmoothAt A q] :
    Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv 0 f) ∉ q ∨
      Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv 1 f) ∉ q :=
  (MvPolynomial.planeCurve_jacobian_criterion.{0, 0}.1 A f).2.2.2 hf q

end PlaneCurveJacobianCriterionTest
