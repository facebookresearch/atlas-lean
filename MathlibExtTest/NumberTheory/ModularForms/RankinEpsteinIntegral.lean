/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinEpsteinIntegral

/-! Tests for `MathlibExt.NumberTheory.ModularForms.RankinEpsteinIntegral`. -/

namespace RankinEpsteinIntegralTest

#check @MetaMathlibExt.rankinEpsteinIntegral_properties

open MetaMathlibExt in
-- At `N = 6`, `d = 2`, `z = 2i`, `k = 1`, `f = 1` and `g = i`, the integrand is
-- `1 · conj(i) · 2 · Λ₀(6 · 2i / 2, s) = -2i · Λ₀(6i, s)`: the conjugate falls on `g`, and the
-- theta argument is `Nz/d`.
example (s : ℂ) :
    rankinEpsteinIntegrand 6 1 (fun _ => 1) (fun _ => Complex.I) 2 s
      ⟨2 * Complex.I, by simp⟩ = -2 * Complex.I * binaryThetaΛ₀ (6 * Complex.I) s := by
  have harg : ((6 : ℕ) : ℂ) * (2 * Complex.I) / ((2 : ℕ) : ℂ) = 6 * Complex.I := by
    push_cast; ring
  simp only [rankinEpsteinIntegrand, UpperHalfPlane.im, harg]
  congr 1
  simp [Complex.conj_I]
  ring

end RankinEpsteinIntegralTest
