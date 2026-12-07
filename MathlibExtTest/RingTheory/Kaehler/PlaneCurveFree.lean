/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Kaehler.PlaneCurveFree
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Tests for `MathlibExt.RingTheory.Kaehler.PlaneCurveFree`. -/

namespace PlaneCurveKaehlerFreeTest

open MvPolynomial

#check @exists_basis_tensor_kaehler_planeCurve

variable {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A)

/-- Away from `∂f/∂y`, the differentials are free on `dx`. -/
example : ∃ b : Module.Basis (Fin 1)
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {f}) (pderiv 1 f)))
      (TensorProduct (MvPolynomial (Fin 2) A ⧸ Ideal.span {f})
        (Localization.Away (Ideal.Quotient.mk (Ideal.span {f}) (pderiv 1 f)))
        Ω[MvPolynomial (Fin 2) A ⧸ Ideal.span {f}⁄A]),
    b 0 = 1 ⊗ₜ KaehlerDifferential.D A _ (Ideal.Quotient.mk (Ideal.span {f}) (X 0)) :=
  exists_basis_tensor_kaehler_planeCurve f _ (IsLocalization.Away.algebraMap_isUnit _)

end PlaneCurveKaehlerFreeTest
