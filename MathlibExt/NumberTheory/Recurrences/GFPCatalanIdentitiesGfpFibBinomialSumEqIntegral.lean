/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Binomial sum of generalized Fibonacci polynomials as an integral

This file proves `MetaMathlibExt.gfp_fib_binomial_sum_eq_integral` (Proposition 5.2 of the source
below): for the Fibonacci-type generalized Fibonacci polynomials `F_m` with recurrence
coefficients `d` and `g`, a real `x` with `d(x)² + 4 g(x) ≥ 0` and `g(x) ≠ 0`, an extension
`Φ : ℤ → ℝ` of `m ↦ F_m(x)` satisfying the recurrence at every integer, a real `k ≥ 2` and an
integer `n ≥ 1`, the binomial sum
`∑ i ∈ range (n + 1), (-1) ^ (n + 1) C(n, i) (k + 1) ^ i (k - 1) ^ (n - i) g(x) ^ i Φ(n - 2 i)`
equals `n ∫ y in -k..k, (y √(d(x)² + 4 g(x)) + d(x)) ^ (n - 1)`.
The source (Díaz Noguera and coauthors, §2, (2.1)) takes nonzero `d, g ∈ ℚ[X]`; this
version evaluates integer polynomials at a real point and also permits `d` to be the zero
polynomial.

Write `D = d(x)`, `G = g(x)` and `s = √(D² + 4 G)`. Since `G ≠ 0`, `Φ` is determined by
`Φ 0 = 0`, `Φ 1 = 1` and the recurrence. If `s ≠ 0`, then `Φ m = (α ^ m - β ^ m) / s` with
`α, β = (D ± s) / 2`, the binomial theorem evaluates the sum as
`((D + k s) ^ n - (D - k s) ^ n) / s`, and the substitution `y ↦ s y + D` gives the same value
for `n` times the integral. If `s = 0`, then `Φ m = m (D / 2) ^ (m - 1)`; the binomial theorem
together with `∑ C(n, i) a ^ i b ^ (n - i) i = n a (a + b) ^ (n - 1)` evaluates the sum, and both
sides equal `2 k n D ^ (n - 1)`. The hypothesis `k ≥ 2` is not used.

## Main statements

* `MetaMathlibExt.gfp_fib_binomial_sum_eq_integral`: the binomial sum of `Φ` as an integral.

## References

* Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
  *Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62
  (2024), Article florez11012023.
-/

namespace MetaMathlibExt

open Polynomial Finset

/-- Two sequences on `ℤ` that satisfy the same recurrence `u (m + 2) = D u (m + 1) + G u m`
with `G ≠ 0` and agree at `0` and `1` agree everywhere. -/
private theorem eq_of_rec {D G : ℝ} (hG : G ≠ 0) {Φ Ψ : ℤ → ℝ}
    (hΦ : ∀ m, Φ (m + 2) = D * Φ (m + 1) + G * Φ m)
    (hΨ : ∀ m, Ψ (m + 2) = D * Ψ (m + 1) + G * Ψ m)
    (h0 : Φ 0 = Ψ 0) (h1 : Φ 1 = Ψ 1) (m : ℤ) : Φ m = Ψ m := by
  suffices h : ∀ m : ℤ, Φ m = Ψ m ∧ Φ (m + 1) = Ψ (m + 1) from (h m).1
  intro m
  induction m using Int.induction_on with
  | zero => simpa using ⟨h0, h1⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    rw [show (i : ℤ) + 1 + 1 = i + 2 by ring, hΦ, hΨ, ih.1, ih.2]
  | pred i ih =>
    refine ⟨?_, by simpa using ih.1⟩
    have h := hΦ (-i - 1)
    have h' := hΨ (-i - 1)
    rw [show -(i : ℤ) - 1 + 2 = -i + 1 by ring, show -(i : ℤ) - 1 + 1 = -i by ring] at h h'
    rw [ih.1, ih.2] at h
    exact mul_left_cancel₀ hG (by linarith)

/-- A nonzero root `r` of `r ^ 2 = D r + G` gives a solution `m ↦ r ^ m` of the recurrence. -/
private theorem zpow_rec {D G r : ℝ} (hr : r ≠ 0) (hroot : r ^ 2 = D * r + G) (m : ℤ) :
    r ^ (m + 2) = D * r ^ (m + 1) + G * r ^ m := by
  rw [zpow_add₀ hr, zpow_add₀ hr, zpow_one, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
    hroot]
  ring

/-- `G ^ i r ^ (n - 2 i) = (-t) ^ i r ^ (n - i)` when `r ≠ 0`, `G = -(r t)` and `i ≤ n`. -/
private theorem pow_mul_zpow {G r t : ℝ} (hr : r ≠ 0) (hG : G = -(r * t)) {n i : ℕ}
    (hi : i ≤ n) : G ^ i * r ^ ((n : ℤ) - 2 * i) = (-t) ^ i * r ^ (n - i) := by
  have h : r ^ ((n : ℤ) - 2 * i) = r ^ (n - i) / r ^ i := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hr]
    congr 1
    push_cast [Nat.cast_sub hi]
    ring
  rw [h, hG]
  field_simp
  ring

/-- The sum `∑ a ^ i b ^ (n - i) C(n, i) i` equals `n a (a + b) ^ (n - 1)`. -/
private theorem sum_pow_mul_pow_mul_choose_mul (a b : ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), a ^ i * b ^ (n - i) * (n.choose i : ℝ) * i =
      n * a * (a + b) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', Nat.add_sub_cancel, add_pow, mul_sum]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hc : ((n + 1).choose (i + 1) : ℝ) * (i + 1 : ℕ) = (n + 1 : ℕ) * n.choose i := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
    rw [Nat.succ_sub_succ]
    push_cast at hc ⊢
    linear_combination a ^ (i + 1) * b ^ (n - i) * hc

-- The proof works for every real `k`; keep the hypothesis `2 ≤ k` of Proposition 5.2.
set_option linter.unusedVariables false in
/-- **Binomial sum of generalized Fibonacci polynomials as an integral.** Let $d$ and $g$ be
polynomials with integer coefficients, let $F_m$ be the generalized Fibonacci polynomials with
$F_0 = 0$, $F_1 = 1$ and $F_{m+2} = d F_{m+1} + g F_m$, and let $x$ be a real number with
$d(x)^2 + 4 g(x) \ge 0$ and $g(x) \ne 0$. Let $\Phi \colon \mathbb{Z} \to \mathbb{R}$ satisfy
$\Phi(m) = F_m(x)$ for $m \ge 0$ and $\Phi(m+2) = d(x) \Phi(m+1) + g(x) \Phi(m)$ for every integer
$m$. Then for every real $k \ge 2$ and every integer $n \ge 1$,
$$\sum_{i=0}^{n} (-1)^{n+1} \binom{n}{i} (k+1)^i (k-1)^{n-i} g(x)^i \, \Phi(n-2i)
  = n \int_{-k}^{k} \Big(y \sqrt{d(x)^2 + 4 g(x)} + d(x)\Big)^{n-1} dy.$$

The extension $\Phi$ of $m \mapsto F_m(x)$ to negative indices exists only when $g(x) \ne 0$: if
$g(x) = 0$, the recurrence at $m = -1$ forces $F_1(x) = d(x) F_0(x) = 0$.

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Proposition 5.2 (`fq-2024-florez11012023-prop-5.2`). -/
public theorem gfp_fib_binomial_sum_eq_integral (d g : ℤ[X]) (x : ℝ)
    (hx : 0 ≤ aeval x d ^ 2 + 4 * aeval x g) (hg : aeval x g ≠ 0) (F : ℤ → ℝ)
    (hF : ∀ m : ℕ, F m = aeval x (generalizedFibonacciPolynomial 0 1 d g m))
    (hrec : ∀ m : ℤ, F (m + 2) = aeval x d * F (m + 1) + aeval x g * F m)
    {k : ℝ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i) *
        aeval x g ^ i * F ((n : ℤ) - 2 * i) =
      n * ∫ y in -k..k, (y * Real.sqrt (aeval x d ^ 2 + 4 * aeval x g) + aeval x d) ^ (n - 1) := by
  set D := aeval x d
  set G := aeval x g
  set s := Real.sqrt (D ^ 2 + 4 * G)
  have hs2 : s ^ 2 = D ^ 2 + 4 * G := Real.sq_sqrt hx
  have hF0 : F 0 = 0 := by simpa using hF 0
  have hF1 : F 1 = 1 := by simpa using hF 1
  have hsign : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rcases eq_or_ne s 0 with hs0 | hs0
  · -- Repeated root `D / 2`.
    have hG : G = -(D / 2) ^ 2 := by nlinarith
    have hα : D / 2 ≠ 0 := fun h => hg (by rw [hG, h]; ring)
    have hΦ : ∀ m : ℤ, F m = m * (D / 2) ^ (m - 1) := by
      refine eq_of_rec hg hrec (fun m => ?_) (by simpa using hF0) (by simpa using hF1)
      rw [show m + 2 - 1 = (m - 1) + 2 by ring, show m + 1 - 1 = (m - 1) + 1 by ring,
        zpow_add₀ hα, zpow_add₀ hα, zpow_one, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, hG]
      push_cast
      ring
    have hterm : ∀ i ∈ range (n + 1), (-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i *
        (k - 1) ^ (n - i) * G ^ i * F ((n : ℤ) - 2 * i) =
          (-1) ^ (n + 1) * (D / 2) ^ (n - 1) *
            ((-(k + 1)) ^ i * (k - 1) ^ (n - i) * (n.choose i : ℝ) * n -
              2 * ((-(k + 1)) ^ i * (k - 1) ^ (n - i) * (n.choose i : ℝ) * i)) := by
      intro i hi
      have key : G ^ i * (D / 2) ^ ((n : ℤ) - 2 * i - 1) = (-1) ^ i * (D / 2) ^ (n - 1) := by
        have e : ((n - 1 : ℕ) : ℤ) = ((2 * i : ℕ) : ℤ) + ((n : ℤ) - 2 * i - 1) := by
          push_cast [Nat.cast_sub hn]
          ring
        rw [hG, neg_pow, ← pow_mul, ← zpow_natCast (D / 2) (n - 1), e, zpow_add₀ hα,
          zpow_natCast]
        ring
      rw [hΦ, neg_pow (k + 1)]
      push_cast
      linear_combination ((-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i) *
        ((n : ℝ) - 2 * i)) * key
    have hI : n * ∫ y in -k..k, (y * s + D) ^ (n - 1) = n * (2 * k * D ^ (n - 1)) := by
      rw [hs0]
      simp only [mul_zero, zero_add, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, ← sum_mul, ← mul_sum, ← add_pow,
      sum_pow_mul_pow_mul_choose_mul, hI]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h2m : (D / 2) ^ m * 2 ^ m = D ^ m := by
      rw [← mul_pow]
      ring_nf
    have hsign' : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    rw [show -(k + 1) + (k - 1) = -2 by ring]
    simp only [neg_pow (2 : ℝ)]
    push_cast
    linear_combination (m + 1) * 2 * k * ((-1) ^ m) ^ 2 * h2m + (m + 1) * 2 * k * D ^ m * hsign'
  · -- Distinct roots `α` and `β`.
    set α := (D + s) / 2 with hα_def
    set β := (D - s) / 2 with hβ_def
    have hαβ : G = -(α * β) := by
      rw [hα_def, hβ_def]
      linear_combination (-1 / 4) * hs2
    have hα : α ≠ 0 := fun h => hg (by rw [hαβ, h, zero_mul, neg_zero])
    have hβ : β ≠ 0 := fun h => hg (by rw [hαβ, h, mul_zero, neg_zero])
    have hαroot : α ^ 2 = D * α + G := by
      rw [hα_def]
      linear_combination (1 / 4) * hs2
    have hβroot : β ^ 2 = D * β + G := by
      rw [hβ_def]
      linear_combination (1 / 4) * hs2
    have hΦ : ∀ m : ℤ, F m = (α ^ m - β ^ m) / s := by
      refine eq_of_rec hg hrec (fun m => ?_) (by simp [hF0]) ?_
      · rw [zpow_rec hα hαroot, zpow_rec hβ hβroot]
        ring
      · rw [hF1, zpow_one, zpow_one, hα_def, hβ_def]
        field_simp
        ring
    have hterm : ∀ i ∈ range (n + 1), (-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i *
        (k - 1) ^ (n - i) * G ^ i * F ((n : ℤ) - 2 * i) =
          (-1) ^ (n + 1) / s * ((-(k + 1) * β) ^ i * ((k - 1) * α) ^ (n - i) * n.choose i -
            (-(k + 1) * α) ^ i * ((k - 1) * β) ^ (n - i) * n.choose i) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have h1 := pow_mul_zpow hα hαβ hi'
      have h2 := pow_mul_zpow hβ (show G = -(β * α) by rw [hαβ, mul_comm]) hi'
      rw [neg_pow] at h1 h2
      rw [hΦ, mul_pow, mul_pow, mul_pow, mul_pow, neg_pow (k + 1)]
      linear_combination ((-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i) /
        s) * (h1 - h2)
    have hI : n * ∫ y in -k..k, (y * s + D) ^ (n - 1) =
        s⁻¹ * ((s * k + D) ^ n - (s * -k + D) ^ n) := by
      have h := intervalIntegral.integral_comp_mul_add (a := -k) (b := k)
        (fun y : ℝ => y ^ (n - 1)) hs0 D
      simp_rw [mul_comm _ s]
      rw [h, integral_pow, Nat.sub_add_cancel hn, smul_eq_mul, Nat.cast_sub hn, Nat.cast_one,
        sub_add_cancel]
      field_simp
    rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, ← add_pow, ← add_pow, hI,
      show -(k + 1) * β + (k - 1) * α = -(s * -k + D) by rw [hα_def, hβ_def]; ring,
      show -(k + 1) * α + (k - 1) * β = -(s * k + D) by rw [hα_def, hβ_def]; ring,
      neg_pow (s * -k + D), neg_pow (s * k + D)]
    linear_combination s⁻¹ * ((s * k + D) ^ n - (s * -k + D) ^ n) * hsign

end MetaMathlibExt
