/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StickelbergerIntegralMultiplierCoefficients

open MonoidAlgebra MetaMathlibExt

example :
    let G := (ZMod 5)ˣ
    let θ : MonoidAlgebra ℚ G := ofCoeff (Finsupp.equivFunOnFinite.symm
      (fun g : G ↦ (((g⁻¹ : G) : ZMod 5).val : ℚ) / 5))
    let b := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
    ((single 1 (2 : ℚ) - single b 1) * θ).coeff (1 : G) = 0 := by
  have h := stickelberger_integral_multiplier_coefficients 5 (by decide) 2 (by decide)
    (by decide) (1 : (ZMod 5)ˣ)
  rw [show (((1 : (ZMod 5)ˣ) : ZMod 5).val : ℚ) = 1 from rfl] at h
  rw [inv_one] at h
  exact h.trans (by decide +kernel)
