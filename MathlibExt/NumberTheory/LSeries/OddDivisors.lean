/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The Dirichlet series for powers of odd divisors

## References

* R. J. Mathar, *Survey of Dirichlet series of multiplicative arithmetic functions*, §3.12.
-/

namespace Nat
open Complex Finset
open DirichletCharacter (LFunction_eq_LSeries LFunctionTrivChar
  LFunctionTrivChar_eq_mul_riemannZeta)

/-- **Dirichlet series for odd-divisor sums.** For every nonnegative integer $k$ and every complex
number $s$ with $\Re(s)>k+1$, the series whose coefficient at $n$ is the sum of $d^k$ over the odd
divisors $d$ of $n$ converges absolutely to $(1-2^{k-s})\zeta(s)\zeta(s-k)$.

Source: R. J. Mathar, [*Survey of Dirichlet series of multiplicative arithmetic functions*](https://arxiv.org/pdf/1106.4038v2), §3.12, (3.74), p. 15. Mathar states the product identity; absolute convergence for $\Re(s)>k+1$
is proved here. -/
public theorem LSeriesHasSum_oddDivisorPow (k : ℕ) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => ∑ d ∈ n.divisors.filter Odd, (d : ℂ) ^ k) s
      ((1 - (2 : ℂ) ^ ((k : ℂ) - s)) * riemannZeta s * riemannZeta (s - k)) := by
  let χ : DirichletCharacter ℂ 2 := 1
  let u := s - k
  have hu : 1 < u.re := by simpa [u, sub_re] using (lt_sub_iff_add_lt'.mpr hs)
  have hu₁ : u ≠ 1 := by intro h; simp [h] at hu
  have hs₁ : 1 < s.re := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hχ (d : ℕ) : χ d = if Odd d then 1 else 0 := by
    split_ifs with h
    · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime d 2).mpr h.coprime_two_right)
    · exact χ.map_nonunit (fun hu => h ((ZMod.isUnit_iff_coprime d 2).mp hu).odd_of_right)
  have hL := (χ.LSeriesSummable_of_one_lt_re hu).LSeriesHasSum
  rw [← LFunction_eq_LSeries χ hu] at hL
  change LSeriesHasSum _ u (LFunctionTrivChar 2 u) at hL
  rw [LFunctionTrivChar_eq_mul_riemannZeta hu₁, Nat.prime_two.primeFactors,
    prod_singleton, Nat.cast_ofNat] at hL
  let f (d : ℕ) : ℂ := if Odd d then (d : ℂ)^k else 0
  have hf : LSeriesHasSum f s ((1-(2 : ℂ)^(-u))*riemannZeta u) := by
    refine (show HasSum _ _ from hL).congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · simp only [LSeries.term_of_ne_zero hn, f, hχ, u, cpow_sub _ _ (Nat.cast_ne_zero.mpr hn),
        cpow_natCast]; split_ifs <;> simp
  have H := hf.convolution (LSeriesHasSum_one hs₁)
  rw [show (1-(2 : ℂ)^(-u))*riemannZeta u*riemannZeta s =
      (1-(2 : ℂ)^((k : ℂ)-s))*riemannZeta s*riemannZeta (s-k) by simp [u, mul_right_comm]] at H
  refine (LSeriesHasSum_congr _ _ ?_).mp H
  intro n _
  rw [LSeries.convolution_def, sum_filter]; dsimp only; simp only [Pi.one_apply, mul_one]
  exact Nat.sum_divisorsAntidiagonal (fun d _ => f d)

end Nat
