/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HeckeUAdjointGamma0

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeUAdjointGamma0`. -/

open CongruenceSubgroup ModularForm MeasureTheory

namespace MathlibExtTest.HeckeUAdjointGamma0

-- Each representative of `U_p` moves across the pairing as `diag(p, 1)`, for every prime `p`.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (j : ℕ) (f g : CuspForm (Gamma0 N) 2) :
    ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 (⇑f ∣[(2 : ℤ)] heckeUpperMatrix p j) ⇑g τ =
      ∫ τ in gammaFundamentalSet (Gamma (p * (p * N))).adjoinNegOne,
        UpperHalfPlane.petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] heckeDiagMatrix p) τ :=
  CuspForm.setIntegral_petersson_heckeUpperMatrix hp j f g

end MathlibExtTest.HeckeUAdjointGamma0
