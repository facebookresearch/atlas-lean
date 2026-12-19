/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenEllipticFunctionIsPolynomialInWeierstrassP

#print axioms MathlibExt.NumberTheory.even_elliptic_function_is_polynomial_in_weierstrass_p

-- A sixth-order pole lies strictly outside the double-pole theorem's hypothesis.
example (L : PeriodPair) : meromorphicOrderAt (L.weierstrassP ^ 3) 0 = ((-6 : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_pow (L.meromorphic_weierstrassP 0),
    L.order_weierstrassP 0 (zero_mem _)]
  rfl

example (L : PeriodPair) : ∃ P : Polynomial ℂ,
    ∀ z ∉ L.lattice, (L.weierstrassP z)^3 = P.eval (L.weierstrassP z) := by
  apply MathlibExt.NumberTheory.even_elliptic_function_is_polynomial_in_weierstrass_p L
  · exact ⟨fun z ↦ (L.meromorphic_weierstrassP z).pow 3,
      fun w z ↦ congrArg (· ^ 3) (L.periodic_weierstrassP w z)⟩
  · exact fun z ↦ congrArg (· ^ 3) (L.weierstrassP_neg z)
  · exact fun z hz ↦ (L.analyticOnNhd_weierstrassP z hz).pow 3
