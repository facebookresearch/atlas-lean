/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.LSeries.TwistedFactorEulerProduct

/-!
# The Liouville twist times two twisted factor series

Let `D ≠ -1` be an integer and let `a : ℕ → ℂ` be multiplicative with `a 1 = 1`, satisfying
`a(p^{k+2}) = a_p a(p^{k+1}) - p a(p^k)` at the primes `p ∤ N` and
`a(p^{k+2}) = a_p a(p^{k+1})` at the primes `p ∣ N`, as the coefficients of a normalized
weight-two newform with trivial nebentypus on `Γ₀(N)` do. Let `γ`, `η` be completely
multiplicative with `|γ|, |η| ≤ 1` and with `A_p = γ(p)√p`, `B_p = η(p)√p` satisfying
`A_p + B_p = a_p` and `A_p B_p = p` (`p ∤ N`), resp. `0` (`p ∣ N`). Then
`λa ⍟ (twistedFactorCoeff D γ ⍟ twistedFactorCoeff D η) = χ_D a` on `n ≠ 0`, where
`λ(n) = (-1)^{Ω(n)}` (`MetaMathlibExt.liouvilleTwist_convolution_twistedFactor_eq`): formally,
the series `G` of Oesterlé's construction satisfies `L(λa, s) G(s) = L(χ_D a, s)`.

## Proof

All three sides are multiplicative, so it suffices to compare them at prime powers. There the
local series of `λa` is `1/(1 + a_p X + q X²)`, `q = A_p B_p`, that of the twisted factor
series is `(1 + A_p X)(1 + B_p X)/((1 - χ(p) A_p X)(1 - χ(p) B_p X))`
(`MetaMathlibExt.twistedFactorCoeff_eulerProduct`), and their product is
`1/(1 - χ(p) a_p X + χ(p)² q X²)`, the local series of `χ_D a`.

## Main results

* `MetaMathlibExt.liouvilleTwist_convolution_twistedFactor_eq`.
-/

@[expose] public section

open ArithmeticFunction PowerSeries
open scoped LSeries.notation

namespace MetaMathlibExt

namespace OesterleProp2TwistIdentity

open AbsMoebiusKronecker

-- The local identity: with `u` the coefficients of `1/(1 - tX + qX²)`, `t = A + B`, `q = AB`,
-- `(1/(1 + tX + qX²)) · ((1 + AX)(1 + BX)/((1 - cAX)(1 - cBX))) = 1/(1 - ctX + c²qX²)`.
private theorem series_identity (u : ℕ → ℂ) (t q A B c : ℂ) (hu0 : u 0 = 1) (hu1 : u 1 = t)
    (hrec : ∀ k, u (k + 2) = t * u (k + 1) - q * u k) (hAB : A + B = t) (hAB' : A * B = q) :
    PowerSeries.mk (fun k => (-1) ^ k * u k) *
      (((1 + PowerSeries.C A * X) * PowerSeries.mk (fun k => (c * A) ^ k)) *
        ((1 + PowerSeries.C B * X) * PowerSeries.mk (fun k => (c * B) ^ k))) =
    PowerSeries.mk (fun k => c ^ k * u k) := by
  set V : PowerSeries ℂ := PowerSeries.mk (fun k => (-1) ^ k * u k) with hV
  set W : PowerSeries ℂ := PowerSeries.mk (fun k => c ^ k * u k) with hW
  set GA : PowerSeries ℂ := PowerSeries.mk (fun k => (c * A) ^ k) with hGA
  set GB : PowerSeries ℂ := PowerSeries.mk (fun k => (c * B) ^ k) with hGB
  have hVP : V * (1 + C t * X + C q * X ^ 2) = 1 := by
    ext k
    rw [mul_add, mul_add, mul_one, map_add, map_add, coeff_one]
    rw [show V * (C t * X) = C t * (V * X ^ 1) by ring,
      show V * (C q * X ^ 2) = C q * (V * X ^ 2) by ring,
      coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X_pow', hV]
    rcases k with _ | _ | k
    · simp [hu0]
    · simp [hu0, hu1]
    · simp only [coeff_mk, show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ite_true,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, hrec,
        show k + 2 ≠ 0 by omega, ite_false]
      ring
  have hWP : W * (1 - C (c * t) * X + C (c ^ 2 * q) * X ^ 2) = 1 := by
    ext k
    rw [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_one]
    rw [show W * (C (c * t) * X) = C (c * t) * (W * X ^ 1) by ring,
      show W * (C (c ^ 2 * q) * X ^ 2) = C (c ^ 2 * q) * (W * X ^ 2) by ring,
      coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X_pow', hW]
    rcases k with _ | _ | k
    · simp [hu0]
    · simp [hu0, hu1]
    · simp only [coeff_mk, show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ite_true,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, hrec,
        show k + 2 ≠ 0 by omega, ite_false]
      ring
  have hgeom : ∀ z : ℂ, PowerSeries.mk (fun k => z ^ k) * (1 - C z * X) = 1 := by
    intro z
    ext k
    rw [mul_sub, mul_one, map_sub, coeff_one,
      show PowerSeries.mk (fun k => z ^ k) * (C z * X) =
        C z * (PowerSeries.mk (fun k => z ^ k) * X ^ 1) by ring,
      coeff_C_mul, coeff_mul_X_pow']
    rcases k with _ | k
    · simp
    · simp [pow_succ]; ring
  have hP : (1 + C A * X) * (1 + C B * X) = (1 + C t * X + C q * X ^ 2 : PowerSeries ℂ) := by
    rw [← hAB, ← hAB', map_add, map_mul]; ring
  have hQ : (1 - C (c * A) * X) * (1 - C (c * B) * X) =
      (1 - C (c * t) * X + C (c ^ 2 * q) * X ^ 2 : PowerSeries ℂ) := by
    rw [← hAB, ← hAB']; simp only [map_mul, map_add, map_pow]; ring
  calc V * ((1 + C A * X) * GA * ((1 + C B * X) * GB))
      = V * ((1 + C A * X) * GA * ((1 + C B * X) * GB)) *
          (W * ((1 - C (c * A) * X) * (1 - C (c * B) * X))) := by rw [hQ, hWP, mul_one]
    _ = (V * ((1 + C A * X) * (1 + C B * X))) * (GA * (1 - C (c * A) * X)) *
          (GB * (1 - C (c * B) * X)) * W := by ring
    _ = W := by rw [hP, hVP, hGA, hGB, hgeom, hgeom]; ring

private theorem toAF_apply (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) : toArithmeticFunction f n = f n := by
  simp [toArithmeticFunction, hn]

private theorem toAF_mul_apply (f g : ℕ → ℂ) (n : ℕ) :
    (toArithmeticFunction f * toArithmeticFunction g) n = (f ⍟ g) n := rfl

private theorem toAF_conv (f g : ℕ → ℂ) :
    toArithmeticFunction (f ⍟ g) = toArithmeticFunction f * toArithmeticFunction g :=
  ArithmeticFunction.toArithmeticFunction_eq_self _

private theorem isMultiplicative_toAF (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n) :
    (toArithmeticFunction f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [toAF_apply f one_ne_zero, h1], fun {m n} hm hn hmn => ?_⟩
  rw [toAF_apply f (mul_ne_zero hm hn), toAF_apply f hm, toAF_apply f hn, hmul m n hmn]

end OesterleProp2TwistIdentity

open OesterleProp2TwistIdentity AbsMoebiusKronecker

-- `λa ⍟ (twistedFactorCoeff D γ ⍟ twistedFactorCoeff D η) = χ_D a` on `n ≠ 0`, for `D ≠ -1`,
-- a multiplicative `a` with `a 1 = 1` satisfying `a(p^{k+2}) = a_p a(p^{k+1}) - p a(p^k)` at
-- `p ∤ N` and `a(p^{k+2}) = a_p a(p^{k+1})` at `p ∣ N` (as the coefficients of a normalized
-- weight-two newform with trivial nebentypus on `Γ₀(N)` do), and completely multiplicative `γ`,
-- `η` with `|γ|, |η| ≤ 1`, `γ(p)√p + η(p)√p = a_p` and `γ(p)√p η(p)√p = p` (`p ∤ N`), resp. `0`
-- (`p ∣ N`).
theorem liouvilleTwist_convolution_twistedFactor_eq {N : ℕ} {D : ℤ} (hD : D ≠ -1)
    {a : ℕ → ℂ} (ha1 : a 1 = 1) (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hgood : ∀ p k : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k))
    (hbad : ∀ p k : ℕ, p.Prime → p ∣ N → a (p ^ (k + 2)) = a p * a (p ^ (k + 1)))
    (γ η : ℕ →*₀ ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) (hη : ∀ n, ‖η n‖ ≤ 1)
    (hsum : ∀ p : ℕ, p.Prime → γ p * (√(p : ℝ) : ℂ) + η p * (√(p : ℝ) : ℂ) = a p)
    (hprod : ∀ p : ℕ, p.Prime →
      γ p * (√(p : ℝ) : ℂ) * (η p * (√(p : ℝ) : ℂ)) = if p ∣ N then 0 else (p : ℂ))
    {n : ℕ} (hn : n ≠ 0) :
    ((fun n => (-1) ^ cardFactors n * a n) ⍟
      (twistedFactorCoeff D γ ⍟ twistedFactorCoeff D η)) n = (kroneckerSym D n : ℂ) * a n := by
  set la : ℕ → ℂ := fun n => (-1) ^ cardFactors n * a n with hla
  set ca : ℕ → ℂ := fun n => (kroneckerSym D n : ℂ) * a n with hca
  set g : ℕ → ℂ := twistedFactorCoeff D γ ⍟ twistedFactorCoeff D η with hg
  obtain ⟨hmγ, hserγ, -⟩ := twistedFactorCoeff_eulerProduct hD γ hγ
  obtain ⟨hmη, hserη, -⟩ := twistedFactorCoeff_eulerProduct hD η hη
  have hmla : (toArithmeticFunction la).IsMultiplicative :=
    isMultiplicative_toAF la (by simp [hla, ha1])
    (fun m n hmn => by
      rcases eq_or_ne m 0 with rfl | hm
      · rw [Nat.coprime_zero_left] at hmn; subst hmn; simp [hla, ha1]
      rcases eq_or_ne n 0 with rfl | hn
      · rw [Nat.coprime_zero_right] at hmn; subst hmn; simp [hla, ha1]
      simp only [hla, cardFactors_mul hm hn, pow_add, hmul m n hmn]
      ring)
  have hmca : (toArithmeticFunction ca).IsMultiplicative := isMultiplicative_toAF ca
    (by simp [hca, kroneckerSym_one, ha1])
    (fun m n hmn => by
      simp only [hca, kroneckerSym_mul D hD, hmul m n hmn, Int.cast_mul]
      ring)
  have hmg : (toArithmeticFunction g).IsMultiplicative := by
    rw [hg, toAF_conv]; exact hmγ.mul hmη
  have hkey : toArithmeticFunction la * toArithmeticFunction g = toArithmeticFunction ca := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hmla.mul hmg) _ hmca]
    intro p k hp
    have hid := series_identity (fun i => a (p ^ i)) (a p) (if p ∣ N then 0 else (p : ℂ))
      (γ p * (√(p : ℝ) : ℂ)) (η p * (√(p : ℝ) : ℂ)) (kroneckerSym D p : ℂ) (by simp [ha1])
      (by simp)
      (fun k => by
        by_cases hpN : p ∣ N
        · simp [hbad p k hp hpN, hpN]
        · simp [hgood p k hp hpN, hpN])
      (hsum p hp) (hprod p hp)
    have hc := congrArg (coeff k) hid
    rw [toAF_mul_apply, toAF_apply _ (pow_ne_zero _ hp.ne_zero)]
    have hLa : PowerSeries.mk (fun k => la (p ^ k)) =
        PowerSeries.mk (fun k => (-1) ^ k * a (p ^ k)) := by
      ext k; simp [hla, cardFactors_apply_prime_pow hp]
    have hG : PowerSeries.mk (fun k => g (p ^ k)) =
        ((1 + PowerSeries.C (γ p * (√(p : ℝ) : ℂ)) * PowerSeries.X) *
          PowerSeries.mk (fun k => ((kroneckerSym D p : ℂ) * (γ p * (√(p : ℝ) : ℂ))) ^ k)) *
        ((1 + PowerSeries.C (η p * (√(p : ℝ) : ℂ)) * PowerSeries.X) *
          PowerSeries.mk (fun k => ((kroneckerSym D p : ℂ) * (η p * (√(p : ℝ) : ℂ))) ^ k)) := by
      rw [hg, LSeries.mk_convolution_prime_pow _ _ hp, hserγ p hp, hserη p hp]
    have hconv := congrArg (coeff k) (LSeries.mk_convolution_prime_pow la g hp)
    rw [coeff_mk, hLa, hG, hc, coeff_mk] at hconv
    rw [hconv, hca]
    simp only [kroneckerSym_pow hD, Int.cast_pow]
  have := congrArg (fun F : ArithmeticFunction ℂ => F n) hkey
  rwa [toAF_mul_apply, toAF_apply _ hn] at this

end MetaMathlibExt
