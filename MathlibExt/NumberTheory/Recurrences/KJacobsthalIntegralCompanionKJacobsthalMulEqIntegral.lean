/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.Recurrences.KJacobsthal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integral representation of the companion k-Jacobsthal numbers

We prove the integral representation of the companion `k`-Jacobsthal numbers at multiples:
`companionKJacobsthal_mul_eq_integral`, and Theorem 9, `two_mul_companionKJacobsthal`, which the
integral proof uses.

For natural numbers $k$, $\ell$ and $n$, the integral for $J_{k,\ell n}$ is the specialization
with companion initial values $(0,1)$, and the integral for $j_{k,\ell n}$ uses $(2,k)$.
Both formulas also cover $k=0$, which the paper excludes. The exponent $n-1$ is an integer;
at $n=0$ the integral for $J_{k,\ell n}$ has a vanishing prefactor.

For natural numbers $k$ and $n$, taking $\ell=2$ gives integrals for $j_{k,2n}$ and
$j_{k,2n+1}$, using $(2,k)$ and $(k,k^2+4)$ respectively. Both formulas also cover $k=0$.

For natural numbers $k$ and $n$, the formulas for $J_{k,2n}$ and $J_{k,2n+1}$ likewise
follow by taking $\ell=2$, with the odd index using companion initial values $(1,k)$.
This covers $k=0$ as well as the positive values in the source.

## References

* Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
  k-Jacobsthal–Lucas Numbers*, INTEGERS 25 (2025), Article A74, pp. 1–15: Theorem 1, p. 3;
  Lemma 2 (the Lucas addition formula); Theorem 2, pp. 4–5; Theorem 3, p. 5, equation (9);
  Theorem 6 (i)–(ii), p. 8;
  Section 4 (the $(0,1)$ and $(2,k)$ specializations), p. 9; Theorem 9, p. 10; and
  Theorem 12, p. 12.
  https://math.colgate.edu/~integers/z74/z74.pdf
* S. Uygun, *On the k-Jacobsthal Lucas Numbers of Arithmetic Indexes*, International Journal
  of Contemporary Mathematical Sciences 11 (2016), no. 4, pp. 173–183, cited by Nilsrakoo and
  Nilsrakoo for Lemma 2(i), the addition formula used for $J_{k,m+1}$.

The Lean proof adapts two existing ones. `integral_affine_mul_affine_zpow_sub_one` follows the
kernel integral first proved for `jacobsthal_mul_add_eq_integral` in
`MathlibExt/NumberTheory/Recurrences/JacobsthalOffsetIntegral.lean`, with `3` replaced by a nonzero
`δ` (its single exceptional point and the local derivative proof of the successor case); that
module now applies it with `δ = 3`. The
characteristic roots `α` and `β` and the Binet formulas in the main proof follow the setup of
`tendsto_lucasU_kJacobsthal_ratio` in `MathlibExt/NumberTheory/Recurrences/KJacobsthal.lean`.
The odd-indexed specialization uses `two_mul_lucasV_add` with second index $1$ from
`LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime.lean`.
-/

namespace MetaMathlibExt

open MeasureTheory

local notation "J[" k ", " n "]" => (lucasU (kJacobsthalParams k) n : ℝ)
local notation "jL[" k ", " n "]" => (lucasV (kJacobsthalParams k) n : ℝ)
local notation "Δ[" k "]" => Real.sqrt ((k : ℝ) ^ 2 + 8)

/-- **Companion $k$-Jacobsthal numbers via Lucas sequences.** For a natural number $k$ and
integers $a, b$, let $\mathcal{J}_{k,n}(a, b)$ be the companion $k$-Jacobsthal numbers, and let
$J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal and $k$-Jacobsthal–Lucas
numbers, the Lucas sequences $U$ and $V$ with parameters $(P, Q) = (k, -2)$. Then for every
natural number $n$, $2\,\mathcal{J}_{k,n}(a, b) = a\,j_{k,n} + (2b - ak)\,J_{k,n}$.

The source states this as $\mathcal{J}_{k,n} = \tfrac{a}{2} j_{k,n} + \tfrac{2b - ak}{2} J_{k,n}$.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 9 (`integers-2025-A74-thm-9`). -/
public theorem two_mul_companionKJacobsthal (k : ℕ) (a b : ℤ) (n : ℕ) :
    2 * companionKJacobsthal k a b n =
      a * lucasV (kJacobsthalParams k) n + (2 * b - a * k) * lucasU (kJacobsthalParams k) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [companionKJacobsthal, lucasU, lucasV]; ring
  | one => simp [companionKJacobsthal, lucasU, lucasV, kJacobsthalParams]
  | more n ih1 ih2 =>
    have hC := companionKJacobsthal_add_two k a b n
    have hU := lucasU_add_two (kJacobsthalParams k) n
    have hV : lucasV (kJacobsthalParams k) (n + 2) =
        (kJacobsthalParams k).p * lucasV (kJacobsthalParams k) (n + 1) -
          (kJacobsthalParams k).q * lucasV (kJacobsthalParams k) n := rfl
    have hp : (kJacobsthalParams k).p = (k : ℤ) := rfl
    have hq : (kJacobsthalParams k).q = -2 := rfl
    rw [hC, hU, hV, hp, hq]
    linear_combination (k : ℤ) * ih2 + 2 * ih1

/-- **Integral of an affine function times a power of an affine function.** For real numbers
$a, b, c, d, \delta$ with $\delta \ne 0$ and $b + \delta a \ne 0$ and every $n \in \mathbb{N}$,
$$\int_{-1}^{1} (n a d + c b + \delta (n + 1) a c x)(b + \delta a x)^{n - 1}\,dx
= (d / \delta + c)(b + \delta a)^n - (d / \delta - c)(b - \delta a)^n,$$
where $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal. The primitive
is $(d / \delta + c x)(b + \delta a x)^n$. -/
public theorem integral_affine_mul_affine_zpow_sub_one (a b c d δ : ℝ)
    (hδ : δ ≠ 0) (h : b + δ * a ≠ 0) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (n * a * d + c * b + δ * (n + 1) * a * c * x) *
      (b + δ * a * x) ^ ((n : ℤ) - 1)) =
      (d / δ + c) * (b + δ * a) ^ n - (d / δ - c) * (b - δ * a) ^ n := by
  cases n with
  | zero =>
    have hne : ∀ᵐ x : ℝ, b + δ * a * x ≠ 0 := by
      by_cases ha : δ * a = 0
      · simpa [ha] using h
      · filter_upwards [volume.ae_ne (-b / (δ * a))] with x hx
        exact fun hz => hx ((eq_div_iff ha).2 (by linarith))
    calc
      _ = ∫ _ in (-1 : ℝ)..1, c := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hne] with x hx
        intro _
        simp only [Nat.cast_zero, zero_mul, zero_add, zero_sub, zpow_neg_one]
        field_simp
      _ = _ := by simp [intervalIntegral.integral_const]; ring
  | succ n =>
    simp only [Nat.cast_succ, add_sub_cancel_right, zpow_natCast]
    let F := fun x : ℝ => (d / δ + c * x) * (b + δ * a * x) ^ (n + 1)
    calc
      _ = F 1 - F (-1) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x _
          have hlin (u v : ℝ) : HasDerivAt (fun y => u + v * y) v x := by
            simpa using ((hasDerivAt_id x).const_mul v).const_add u
          convert (hlin (d / δ) c).fun_mul ((hlin b (δ * a)).fun_pow (n + 1)) using 1
          simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
          field_simp
          ring
        · apply Continuous.intervalIntegrable
          fun_prop
      _ = _ := by simp [F, sub_eq_add_neg]

/-- **Integral representation of the companion $k$-Jacobsthal numbers.** Let $k$, $\ell$, $n$ be
natural numbers and $a, b$ integers. Write $\mathcal{J}_{k,m} = \mathcal{J}_{k,m}(a, b)$ for the
companion $k$-Jacobsthal numbers, $J_{k,m} = U_m(k, -2)$ and $j_{k,m} = V_m(k, -2)$ for the
$k$-Jacobsthal and $k$-Jacobsthal-Lucas numbers, and $\Delta_k = \sqrt{k^2 + 8}$. Then, in
$\mathbb{R}$,
$$
\mathcal{J}_{k,\ell n} = \frac{1}{2^{n+1}} \int_{-1}^{1}
\bigl(a\,j_{k,\ell} + (2b - ak)\,n\,J_{k,\ell} + a(n+1)\Delta_k J_{k,\ell}\,x\bigr)
\bigl(j_{k,\ell} + \Delta_k J_{k,\ell}\,x\bigr)^{n-1}\,dx,
$$
where the power $n - 1$ is an integer power (for $n = 0$ it is the reciprocal).

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 12 (`integers-2025-A74-thm-12`). -/
public theorem companionKJacobsthal_mul_eq_integral (k ℓ n : ℕ) (a b : ℤ) :
    (companionKJacobsthal k a b (ℓ * n) : ℝ) =
      1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
        (a * jL[k, ℓ] + (2 * b - a * k) * n * J[k, ℓ] +
            a * (n + 1) * Δ[k] * J[k, ℓ] * x) *
          (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1) := by
  let α := ((k : ℝ) + Δ[k]) / 2
  let β := ((k : ℝ) - Δ[k]) / 2
  have hΔ : 0 < Δ[k] := Real.sqrt_pos.2 (by positivity)
  have hΔ_ne : Δ[k] ≠ 0 := ne_of_gt hΔ
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hβα : β < α := by dsimp [α, β]; linarith
  have hsum : α + β = ((kJacobsthalParams k).p : ℝ) := by simp [α, β, kJacobsthalParams]; ring
  have hprod : α * β = ((kJacobsthalParams k).q : ℝ) := by
    simp [α, β, kJacobsthalParams]
    nlinarith [Real.sq_sqrt (show 0 ≤ (k : ℝ) ^ 2 + 8 by positivity)]
  have hbinet := (lucas_binet_formulas_of_field (kJacobsthalParams k) α β hsum hprod).1 hβα.ne'
  have hsub : α - β = Δ[k] := by dsimp [α, β]; ring
  have hplus (m : ℕ) : jL[k, m] + Δ[k] * J[k, m] = 2 * α ^ m := by
    rw [(hbinet m).1, (hbinet m).2, hsub]; field_simp; ring
  have hminus (m : ℕ) : jL[k, m] - Δ[k] * J[k, m] = 2 * β ^ m := by
    rw [(hbinet m).1, (hbinet m).2, hsub]; field_simp; ring
  have hpos : 0 < 2 * α ^ ℓ := by positivity
  have h_nonzero : jL[k, ℓ] + Δ[k] * J[k, ℓ] ≠ 0 := by rw [hplus ℓ]; exact ne_of_gt hpos
  have h_comp := two_mul_companionKJacobsthal k a b (ℓ * n)
  have h_comp_real : 2 * ((companionKJacobsthal k a b (ℓ * n) : ℤ) : ℝ) =
      (a : ℝ) * jL[k, ℓ * n] + (((2 * b - a * k : ℤ)) : ℝ) * J[k, ℓ * n] := by
    exact_mod_cast h_comp
  have hU := (hbinet (ℓ * n)).1
  have hV := (hbinet (ℓ * n)).2
  rw [hsub] at hU
  have hC : ((companionKJacobsthal k a b (ℓ * n) : ℤ) : ℝ) =
      ((a : ℝ) * jL[k, ℓ * n] + (((2 * b - a * k : ℤ)) : ℝ) * J[k, ℓ * n]) / 2 := by
    linarith
  have h_kernel :=
    integral_affine_mul_affine_zpow_sub_one J[k, ℓ] jL[k, ℓ]
      (a : ℝ) (((2 * b - a * k : ℤ)) : ℝ) Δ[k] hΔ_ne h_nonzero n
  have h_congr : (∫ x in (-1 : ℝ)..1, (a * jL[k, ℓ] + (2 * b - a * k) * n * J[k, ℓ] +
      a * (n + 1) * Δ[k] * J[k, ℓ] * x) * (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1)) =
      (∫ x in (-1 : ℝ)..1, (n * J[k, ℓ] * (((2 * b - a * k : ℤ)) : ℝ) + (a : ℝ) * jL[k, ℓ] +
        Δ[k] * (n + 1) * J[k, ℓ] * (a : ℝ) * x) *
        (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1)) := by
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring
  rw [h_congr, h_kernel, hplus ℓ, hminus ℓ, hC, hV, hU]
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  simp only [pow_add, pow_mul, mul_pow, pow_one]
  field_simp
  ring

/-- **Integral representation of k-Jacobsthal numbers at multiples.** Let $k$, $\ell$ and $n$ be
natural numbers, let $J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal and
$k$-Jacobsthal–Lucas numbers, and let $\Delta_k = \sqrt{k^2 + 8}$. Then
$$J_{k,\ell n} = \frac{n J_{k,\ell}}{2^n} \int_{-1}^{1}
(j_{k,\ell} + \Delta_k J_{k,\ell} x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 1 (`integers-2025-A74-thm-1`). -/
public theorem lucasU_kJacobsthal_mul_eq_integral (k ℓ n : ℕ) :
    (lucasU (kJacobsthalParams k) (ℓ * n) : ℝ) =
      n * J[k, ℓ] / 2 ^ n *
        ∫ x in (-1 : ℝ)..1, (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1) := by
  have h := companionKJacobsthal_mul_eq_integral k ℓ n 0 1
  rw [companionKJacobsthal_zero_one] at h
  simp only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, sub_zero, mul_one, add_zero] at h
  rw [h, intervalIntegral.integral_const_mul, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Integral representation of k-Jacobsthal–Lucas numbers at multiples.** Let $k$, $\ell$ and
$n$ be natural numbers, let $J_{k,n} = U_n(k, -2)$ and $j_{k,n} = V_n(k, -2)$ be the
$k$-Jacobsthal and $k$-Jacobsthal–Lucas numbers, and let $\Delta_k = \sqrt{k^2 + 8}$. Then
$$j_{k,\ell n} = \frac{1}{2^n} \int_{-1}^{1} (j_{k,\ell} + (n+1) \Delta_k J_{k,\ell} x)
(j_{k,\ell} + \Delta_k J_{k,\ell} x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 3 (`integers-2025-A74-thm-3`). -/
public theorem lucasV_kJacobsthal_mul_eq_integral (k ℓ n : ℕ) :
    (lucasV (kJacobsthalParams k) (ℓ * n) : ℝ) =
      1 / 2 ^ n * ∫ x in (-1 : ℝ)..1,
        (jL[k, ℓ] + (n + 1) * Δ[k] * J[k, ℓ] * x) * (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1)
    := by
  have hV : companionKJacobsthal k 2 k (ℓ * n) = lucasV (kJacobsthalParams k) (ℓ * n) := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    simpa only [sub_self, zero_mul, add_zero] using two_mul_companionKJacobsthal k 2 k (ℓ * n)
  have h := companionKJacobsthal_mul_eq_integral k ℓ n 2 k
  rw [hV] at h
  push_cast at h
  simp only [sub_self, zero_mul, add_zero] at h
  calc
    _ = 1 / (2 : ℝ) ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
          2 * ((jL[k, ℓ] + (n + 1) * Δ[k] * J[k, ℓ] * x) *
            (jL[k, ℓ] + Δ[k] * J[k, ℓ] * x) ^ ((n : ℤ) - 1)) := by
      rw [h]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, pow_succ]
      field_simp

/-- **The companion integral representation at $\ell = 2$.** For natural numbers $k$, $n$ and
integers $a, b$, substituting $J_{k,2} = k$ and $j_{k,2} = k^2 + 4$ into
`companionKJacobsthal_mul_eq_integral` gives
$$\mathcal{J}_{k,2n}(a, b) = \frac{1}{2^{n+1}} \int_{-1}^{1}
\bigl(a(k^2 + 4) + (2b - ak)nk + a(n+1)k\Delta_k x\bigr)(k^2 + 4 + k \Delta_k x)^{n-1}\,dx,$$
with $\Delta_k = \sqrt{k^2 + 8}$ and the integer exponent $n - 1$. -/
private theorem companionKJacobsthal_two_mul_eq_integral (k n : ℕ) (a b : ℤ) :
    (companionKJacobsthal k a b (2 * n) : ℝ) =
      1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
        (a * ((k : ℝ) ^ 2 + 4) + (2 * b - a * k) * n * k + a * (n + 1) * k * Δ[k] * x) *
          ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) := by
  rw [companionKJacobsthal_mul_eq_integral, lucasU_kJacobsthalParams_two,
    lucasV_kJacobsthalParams_two]
  push_cast
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  rw [mul_comm Δ[k] (k : ℝ)]
  ring

/-- **Integral representation of even- and odd-indexed k-Jacobsthal–Lucas numbers.** Let $k$ and
$n$ be natural numbers, let $j_{k,n} = V_n(k, -2)$ be the $k$-Jacobsthal–Lucas numbers and let
$\Delta_k = \sqrt{k^2 + 8}$. Then
$$j_{k,2n} = \frac{1}{2^n} \int_{-1}^{1} (k^2 + 4 + k(n+1) \Delta_k x)
(k^2 + 4 + k \Delta_k x)^{n-1} \, dx$$
and
$$j_{k,2n+1} = \frac{k}{2^{n+1}} \int_{-1}^{1} (n(k^2 + 8) + k^2 + 4 + k(n+1) \Delta_k x)
(k^2 + 4 + k \Delta_k x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 6 (`integers-2025-A74-thm-6`). -/
public theorem lucasV_kJacobsthal_even_odd_eq_integral (k n : ℕ) :
    (lucasV (kJacobsthalParams k) (2 * n) : ℝ) =
        1 / 2 ^ n * ∫ x in (-1 : ℝ)..1,
          ((k : ℝ) ^ 2 + 4 + k * (n + 1) * Δ[k] * x) *
            ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) ∧
      (lucasV (kJacobsthalParams k) (2 * n + 1) : ℝ) =
        k / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
          (n * ((k : ℝ) ^ 2 + 8) + k ^ 2 + 4 + k * (n + 1) * Δ[k] * x) *
            ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) := by
  have hShift (m : ℕ) :
      2 * jL[k, m + 1] = k * jL[k, m] + ((k : ℝ) ^ 2 + 8) * J[k, m] := by
    obtain ⟨hp, hq⟩ := kJacobsthalParams_p_q k
    have h := two_mul_lucasV_add (kJacobsthalParams k) m 1
    rw [lucasV_one, lucasU_one, hp, hq, mul_one] at h
    have h' : 2 * jL[k, m + 1] = jL[k, m] * k + ((k : ℝ) ^ 2 - 4 * (-2)) * J[k, m] := by
      exact_mod_cast h
    linear_combination h'
  have hComp (a b : ℤ) (m : ℕ) :
      2 * (companionKJacobsthal k a b m : ℝ) =
        a * jL[k, m] + (2 * (b : ℝ) - a * k) * J[k, m] := by
    exact_mod_cast two_mul_companionKJacobsthal k a b m
  have hEven (m : ℕ) : (companionKJacobsthal k 2 k m : ℝ) = jL[k, m] := by
    have h := hComp 2 k m
    push_cast at h
    linear_combination h / 2
  have hOdd (m : ℕ) :
      (companionKJacobsthal k k ((k : ℤ) ^ 2 + 4) m : ℝ) = jL[k, m + 1] := by
    have h := hComp k ((k : ℤ) ^ 2 + 4) m
    push_cast at h
    linear_combination (h - hShift m) / 2
  rw [← hEven, ← hOdd, companionKJacobsthal_two_mul_eq_integral,
    companionKJacobsthal_two_mul_eq_integral]
  constructor <;>
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
private theorem companionKJacobsthal_one_k_eq_succ (k m : ℕ) :
    companionKJacobsthal k 1 k m = lucasU (kJacobsthalParams k) (m + 1) := by
  apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
  rw [two_mul_companionKJacobsthal, two_mul_lucasU_add, lucasV_one, lucasU_one,
    (kJacobsthalParams_p_q k).1]
  ring

/-- **Integral representation of even- and odd-indexed k-Jacobsthal numbers.** Let $k$ and $n$
be natural numbers, let $J_{k,n} = U_n(k, -2)$ be the $k$-Jacobsthal numbers and let
$\Delta_k = \sqrt{k^2 + 8}$. Then
$$J_{k,2n} = \frac{kn}{2^n} \int_{-1}^{1} (k^2 + 4 + k \Delta_k x)^{n-1} \, dx$$
and
$$J_{k,2n+1} = \frac{1}{2^{n+1}} \int_{-1}^{1} (nk^2 + k^2 + 4 + k(n+1) \Delta_k x)
(k^2 + 4 + k \Delta_k x)^{n-1} \, dx.$$
Here $n - 1$ is an integer exponent, so for $n = 0$ the power is a reciprocal.

Source: Weerayuth Nilsrakoo and Achariya Nilsrakoo, *An Integral Representation of k-Jacobsthal and
k-Jacobsthal-Lucas Numbers*, INTEGERS 25 (2025), Article A74,
Theorem 2 (`integers-2025-A74-thm-2`). -/
public theorem lucasU_kJacobsthal_even_odd_eq_integral (k n : ℕ) :
    (lucasU (kJacobsthalParams k) (2 * n) : ℝ) =
        k * n / 2 ^ n * ∫ x in (-1 : ℝ)..1, ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) ∧
      (lucasU (kJacobsthalParams k) (2 * n + 1) : ℝ) =
        1 / 2 ^ (n + 1) * ∫ x in (-1 : ℝ)..1,
          (n * (k : ℝ) ^ 2 + k ^ 2 + 4 + k * (n + 1) * Δ[k] * x) *
            ((k : ℝ) ^ 2 + 4 + k * Δ[k] * x) ^ ((n : ℤ) - 1) := by
  rw [← companionKJacobsthal_zero_one, ← companionKJacobsthal_one_k_eq_succ,
    companionKJacobsthal_two_mul_eq_integral, companionKJacobsthal_two_mul_eq_integral]
  constructor <;>
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring

end MetaMathlibExt
