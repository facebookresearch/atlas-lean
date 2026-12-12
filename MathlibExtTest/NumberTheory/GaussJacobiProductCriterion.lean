/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussJacobiProductCriterion

example {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (e : AddChar F ℂ) (he : e ≠ 1) :
    gaussSum χ e * gaussSum χ⁻¹ e ≠ jacobiSum χ χ⁻¹ * gaussSum (χ * χ⁻¹) e :=
  fun H => (FiniteField.gaussSum_product_eq_iff χ χ⁻¹ he).mp H (mul_inv_cancel χ)
