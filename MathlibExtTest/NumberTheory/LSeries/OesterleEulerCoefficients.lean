/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerCoefficients

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleEulerCoefficients`. -/

open MetaMathlibExt.OesterleFundamentalIdentity
open scoped LSeries.notation

namespace OesterleEulerCoefficientsTest

#check @lSeries_coeff_prime_pow_eq

/-- The coefficient at `p⁰ = 1` is `1`. -/
example {g : ℕ → ℂ} {α β α' β' : ℕ → ℂ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) :
    g 1 = 1 := by
  have := lSeries_coeff_prime_pow_eq hg hprod hC2 Nat.prime_two 0
  simpa [eulerFactorCoeff] using this

/-- Combined with the vanishing of the coefficients at the powers of an inert prime, the Euler
factor there is `1` on `Re s > 1/2`. -/
example {g : ℕ → ℂ} {α β α' β' : ℕ → ℂ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) (h0 : ∀ k, 1 ≤ k → g (p ^ k) = 0) (s : ℂ) (hs : 1 / 2 < s.re) :
    eulerFactor α β α' β' p s = 1 :=
  (eulerFactor_eq_of_eulerFactorCoeff_eq_zero hp (hC2 p hp).2.2.1 (hC2 p hp).2.2.2).1
    (fun k hk => (lSeries_coeff_prime_pow_eq hg hprod hC2 hp k).symm.trans (h0 k hk)) s hs

/-- The constant prime-power data `1` satisfy the bound `|a p k| ≤ √(p ^ k)`. -/
theorem one_le_sqrt_prime_pow {p k : ℕ} (hp : p.Prime) : ‖(1 : ℂ)‖ ≤ √((p : ℝ) ^ k) := by
  rw [norm_one]
  exact Real.one_le_sqrt.mpr (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))

/-- `ArithmeticFunction.norm_ofPrimePowerValues_le_sqrt` for the constant data `1`: `|f(n)| ≤ √n`
at every `n`, `n = 0` included. -/
example (n : ℕ) :
    ‖ArithmeticFunction.ofPrimePowerValues (fun _ _ => (1 : ℂ)) n‖ ≤ √(n : ℝ) :=
  ArithmeticFunction.norm_ofPrimePowerValues_le_sqrt fun _ _ hp _ => one_le_sqrt_prime_pow hp

/-- The norm bound over a normed field other than `ℂ`. -/
example (n : ℕ) :
    ‖ArithmeticFunction.ofPrimePowerValues (fun _ _ => (1 : ℝ)) n‖ ≤ √(n : ℝ) :=
  ArithmeticFunction.norm_ofPrimePowerValues_le_sqrt fun p k hp _ => by
    simpa using one_le_sqrt_prime_pow (k := k) hp

/-- Summability and the Euler product for the constant data `1`, for `Re s > 3/2`. -/
example {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (ArithmeticFunction.ofPrimePowerValues (fun _ _ => (1 : ℂ))) s ∧
      HasProd (fun p : Nat.Primes => ∑' k, (1 : ℂ) * ((p : ℂ) ^ (-s)) ^ k)
        (LSeries (ArithmeticFunction.ofPrimePowerValues (fun _ _ => (1 : ℂ))) s) :=
  ⟨ArithmeticFunction.LSeriesSummable_ofPrimePowerValues
      (fun _ _ hp _ => one_le_sqrt_prime_pow hp) hs,
    ArithmeticFunction.LSeries_ofPrimePowerValues_eulerProduct_hasProd (fun _ _ => rfl)
      (fun _ _ hp _ => one_le_sqrt_prime_pow hp) hs⟩

/-- `ofPrimePowerValues e 12 = e 2 2 * e 3 1`, from multiplicativity and the prime-power values. -/
example (e : ℕ → ℕ → ℂ) : ArithmeticFunction.ofPrimePowerValues e 12 = e 2 2 * e 3 1 := by
  have hmul := (ArithmeticFunction.isMultiplicative_ofPrimePowerValues e).map_mul_of_coprime
    (show Nat.Coprime 4 3 by norm_num)
  have h2 := ArithmeticFunction.ofPrimePowerValues_prime_pow e Nat.prime_two two_ne_zero
  have h3 := ArithmeticFunction.ofPrimePowerValues_prime_pow e Nat.prime_three one_ne_zero
  norm_num at h2 h3
  rw [show (12 : ℕ) = 4 * 3 by norm_num, hmul, h2, h3]

/-- `LSeries.convolution_apply_prime_pow` at `k = 1`, over `ℤ`: `(f ⍟ g)(2) = f 1 g 2 + f 2 g 1`. -/
example (f g : ℕ → ℤ) : (f ⍟ g) 2 = f 1 * g 2 + f 2 * g 1 := by
  simpa [Finset.sum_range_succ] using LSeries.convolution_apply_prime_pow f g Nat.prime_two 1

/-- `LSeries.mk_convolution_prime_pow`, read at the coefficient of `X`. -/
example (f g : ℕ → ℤ) :
    PowerSeries.coeff 1
        (PowerSeries.mk (fun k => f (2 ^ k)) * PowerSeries.mk (fun k => g (2 ^ k))) =
      (f ⍟ g) 2 := by
  rw [← LSeries.mk_convolution_prime_pow f g Nat.prime_two, PowerSeries.coeff_mk, pow_one]

/-- The local data of `1 + aX` at `k = 1, 2`. -/
example (a : ℕ → ℂ) (q : ℕ) : linLocal a q 1 = a q ∧ linLocal a q 2 = 0 := by
  constructor <;> simp [linLocal, PowerSeries.coeff_one]

/-- The local data of `(1 + aX)⁻¹` at `k = 1, 2`. -/
example (a : ℕ → ℂ) (q : ℕ) : geomLocal a q 1 = -a q ∧ geomLocal a q 2 = a q ^ 2 := by
  constructor <;> simp [geomLocal]

/-- The hypotheses of `lSeries_coeff_prime_pow_eq` can be met: `g = eulerConvolution α β α' β'`
satisfies them under (C2), by `hasProd_eulerFactor_convolution`. Its coefficient at a prime `p` is
`α_p + β_p - α'_p - β'_p`, which pins the signs of the inverted factors. -/
example {α β α' β' : ℕ → ℂ}
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) :
    eulerConvolution α β α' β' p = α p + β p - α' p - β' p := by
  have h := lSeries_coeff_prime_pow_eq (g := eulerConvolution α β α' β')
    (fun s hs => (hasProd_eulerFactor_convolution hC2 hs).1)
    (fun s hs => (hasProd_eulerFactor_convolution hC2 hs).2) hC2 hp 1
  rw [pow_one] at h
  rw [h, eulerFactorCoeff, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_one,
    PowerSeries.coeff_X]
  ring

/-- `eulerConvolution α β α' β' 1 = 1`, again from the coefficient at `p⁰`. -/
example {α β α' β' : ℕ → ℂ}
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) :
    eulerConvolution α β α' β' 1 = 1 := by
  have h := lSeries_coeff_prime_pow_eq (g := eulerConvolution α β α' β')
    (fun s hs => (hasProd_eulerFactor_convolution hC2 hs).1)
    (fun s hs => (hasProd_eulerFactor_convolution hC2 hs).2) hC2 Nat.prime_two 0
  simpa [eulerFactorCoeff] using h

end OesterleEulerCoefficientsTest
