/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.SplitPrimeClassNumberBound

/-!
# A split prime is at least `(d/4)^{1/h}`

Part 2 of Oesterlé's Lemme 1, in the form used in the closing inequalities: a prime `p` with
`χ_D(p) = 1` satisfies `p ≥ (|D|/4)^{1/h(D)}`
(`MetaMathlibExt.OesterleFundamentalIdentity.natAbs_div_four_rpow_inv_gaussClassNumber_le`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

/-- **A split prime is at least `(|D|/4)^{1/h}`.** Let `D < 0` with `D ≡ 0, 1 (mod 4)`, let
`h = h(D)` be its class number and let `p` be a prime with `χ_D(p) = 1`. Then
`p ≥ (|D| / 4)^{1/h}`.

This is `p^h ≥ |D|/4`
(`natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one`)
taken to the power `1/h`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, Lemme 1, part 2 (p. 318), using §1.4 a)
(p. 312). -/
theorem natAbs_div_four_rpow_inv_gaussClassNumber_le {D : ℤ} (hD : D < 0)
    (h4 : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ} (hp : p.Prime) (hk : kroneckerSym D p = 1) :
    ((D.natAbs : ℝ) / 4) ^ (1 / (gaussClassNumber D : ℝ)) ≤ p := by
  have hle :=
    natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one
      hD h4 hp hk
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases Nat.eq_zero_or_pos (gaussClassNumber D) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero, Real.rpow_zero]
    exact hp1
  · have hle' : (D.natAbs : ℝ) / 4 ≤ (p : ℝ) ^ (gaussClassNumber D : ℝ) := by
      rw [Real.rpow_natCast, div_le_iff₀ (by norm_num)]
      exact_mod_cast (show D.natAbs ≤ p ^ gaussClassNumber D * 4 by rw [mul_comm]; exact hle)
    have hh : (0 : ℝ) < gaussClassNumber D := by exact_mod_cast hpos
    calc ((D.natAbs : ℝ) / 4) ^ (1 / (gaussClassNumber D : ℝ))
        ≤ ((p : ℝ) ^ (gaussClassNumber D : ℝ)) ^ (1 / (gaussClassNumber D : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hle' (by positivity)
      _ = p := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hh.ne', Real.rpow_one]

end OesterleFundamentalIdentity
end MetaMathlibExt
