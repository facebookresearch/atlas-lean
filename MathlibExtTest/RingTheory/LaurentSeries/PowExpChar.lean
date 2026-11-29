/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.LaurentSeries.PowExpChar

/-- Over `𝔽_p`, the coefficients of `f^p` at multiples of `p` are those of `f`. -/
example (p : ℕ) [Fact p.Prime] (f : LaurentSeries (ZMod p)) (k : ℤ) :
    (f ^ p).coeff (p * k) = f.coeff k := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [LaurentSeries.coeff_pow_expChar]
  simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left _ hp, ZMod.frobenius_zmod,
    RingHom.id_apply]
