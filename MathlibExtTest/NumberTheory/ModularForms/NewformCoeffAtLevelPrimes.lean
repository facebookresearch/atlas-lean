/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.NewformCoeffAtLevelPrimes

/-! Tests for `MathlibExt.NumberTheory.ModularForms.NewformCoeffAtLevelPrimes`. -/

open CongruenceSubgroup ModularForm ModularFormClass UpperHalfPlane

namespace MathlibExtTest.NewformCoeffAtLevelPrimes

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

-- Throughout, `f` is a normalized weight-two newform (`hf : f.IsGamma0Newform`).

-- The page statement, both clauses.
example (hf : f.IsGamma0Newform) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    (p ^ 2 ∣ N → qCoeff ⇑f p = 0) ∧
      (¬ p ^ 2 ∣ N → (qCoeff ⇑f p = 1 ∨ qCoeff ⇑f p = -1) ∧
        ∀ W : AtkinLehnerDatum N p, ∃ w : ℂ, (w = 1 ∨ w = -1) ∧
          alSlash W 2 ⇑f = w • ⇑f ∧ qCoeff ⇑f p = -w) :=
  hf.qCoeff_of_prime_dvd hp hpN

-- For a normalized newform `f`, a prime `p` and a datum `W` at `p`, `f ∣ W_p = -a_p f`.
example (hf : f.IsGamma0Newform) {p : ℕ} (hp : p.Prime) (W : AtkinLehnerDatum N p) :
    alSlash W 2 ⇑f = -qCoeff ⇑f p • ⇑f :=
  hf.alSlash_eq_neg_smul hp W

-- Consumer (b): the coefficients at primes dividing the level are real.
example (hf : f.IsGamma0Newform) :
    ∀ p, p.Prime → p ∣ N →
      starRingEnd ℂ ((qExpansion 1 f).coeff p) = (qExpansion 1 f).coeff p :=
  hf.starRingEnd_qExpansion_coeff_of_prime_of_dvd

-- Consumer (c): they have absolute value at most `1`.
example (hf : f.IsGamma0Newform) : ∀ p, p.Prime → p ∣ N → ‖(qExpansion 1 f).coeff p‖ ≤ 1 :=
  hf.norm_qExpansion_coeff_le_one_of_prime_of_dvd

-- At `p = 2` with `4 ∣ N`, `a₂ = 0`.
example (hf : f.IsGamma0Newform) (h : 4 ∣ N) : qCoeff ⇑f 2 = 0 :=
  hf.qCoeff_eq_zero_of_prime_of_sq_dvd Nat.prime_two (by simpa using h)

end MathlibExtTest.NewformCoeffAtLevelPrimes
