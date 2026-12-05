/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HeckeEigenvalueReal

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeEigenvalueReal`. -/

open UpperHalfPlane CongruenceSubgroup

namespace MathlibExtTest.HeckeEigenvalueReal

-- Dot notation, in the `(qExpansion 1 f).coeff` normalization.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : f.IsNormalizedEigenform) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) :
    starRingEnd ℂ ((qExpansion 1 f).coeff p) = (qExpansion 1 f).coeff p :=
  hf.conj_qCoeff_prime hp hpN

-- The imaginary part of `a_p` vanishes.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : f.IsNormalizedEigenform) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) : ((qExpansion 1 f).coeff p).im = 0 :=
  Complex.conj_eq_iff_im.1 (hf.conj_qCoeff_prime hp hpN)

end MathlibExtTest.HeckeEigenvalueReal
