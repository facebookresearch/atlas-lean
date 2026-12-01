/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Lindemann

/-!
# Transcendence of positive even zeta values

Euler's formula expresses each positive even zeta value as a nonzero rational multiple
of a power of `Real.pi`. The transcendence of `Real.pi` follows from Hermite–Lindemann
and `Complex.exp_pi_mul_I`.
-/

private theorem transcendental_complex_pi : Transcendental ℚ (Real.pi : ℂ) := by
  intro hpi
  have hnegOne : IsAlgebraic ℚ (-1 : ℂ) := (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  have hI : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact hnegOne
  have hne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have hexp := MathlibExt.NumberTheory.LindemannWanted.hermite_lindemann _ hne (hpi.mul hI)
  rw [Complex.exp_pi_mul_I] at hexp
  exact hexp hnegOne

private theorem exists_riemannZeta_two_mul_nat_eq_rat_mul_pi_pow {m : ℕ} (hm : 0 < m) :
    ∃ c : ℚ, riemannZeta (2 * (m : ℂ)) = (c : ℂ) * (Real.pi : ℂ) ^ (2 * m) := by
  let c : ℚ := (-1) ^ (m + 1) * 2 ^ (2 * m - 1) * bernoulli (2 * m) / (2 * m).factorial
  refine ⟨c, ?_⟩
  rw [riemannZeta_two_mul_nat (ne_of_gt hm)]
  unfold c
  push_cast
  ring

public section

/-- At a positive even integer, the complex Riemann zeta value is the image of its real part. -/
theorem ofReal_re_riemannZeta_two_mul_nat {m : ℕ} (hm : 0 < m) :
    ((riemannZeta (2 * (m : ℂ))).re : ℂ) = riemannZeta (2 * (m : ℂ)) := by
  obtain ⟨c, hc⟩ := exists_riemannZeta_two_mul_nat_eq_rat_mul_pi_pow hm
  have hreal : riemannZeta (2 * (m : ℂ)) =
      Complex.ofReal ((c : ℝ) * Real.pi ^ (2 * m)) := by
    have hcast : Complex.ofReal (c : ℝ) = (c : ℂ) := map_ratCast Complex.ofRealHom c
    rw [hc, Complex.ofReal_mul, Complex.ofReal_pow, hcast]
  rw [hreal, Complex.ofReal_re]

/-- For every positive natural number `m`, the real Riemann zeta value at `2 * m` is
transcendental over `ℚ`.

See Fischler, Sprang and Zudilin,
[*Many odd zeta values are irrational*](https://doi.org/10.1112/S0010437X1900722X),
*Compositio Mathematica* 155 (2019), 938–952, introduction, p. 938. The proof here uses
Euler's formula and Hermite–Lindemann, not the paper's arguments about odd values. -/
theorem transcendental_riemannZeta_two_mul_nat {m : ℕ} (hm : 0 < m) :
    Transcendental ℚ (riemannZeta (2 * (m : ℂ))).re := by
  refine (transcendental_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mp ?_
  change Transcendental ℚ ((riemannZeta (2 * (m : ℂ))).re : ℂ)
  rw [ofReal_re_riemannZeta_two_mul_nat hm]
  obtain ⟨c, hformula⟩ := exists_riemannZeta_two_mul_nat_eq_rat_mul_pi_pow hm
  have hgt : 1 < (2 * (m : ℂ)).re := by
    rw [← Nat.cast_two, ← Nat.cast_mul, ← Complex.ofReal_natCast, Complex.ofReal_re,
      ← Nat.cast_one, Nat.cast_lt]
    omega
  have hc : (c : ℂ) ≠ 0 := by
    intro hc
    exact riemannZeta_ne_zero_of_one_lt_re hgt (by rw [hformula, hc, zero_mul])
  intro h
  rw [hformula] at h
  have hpow : IsAlgebraic ℚ ((Real.pi : ℂ) ^ (2 * m)) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hc) (isAlgebraic_ratCast ℚ c) h
  exact transcendental_complex_pi (hpow.of_pow (by omega))

/-- The real Riemann zeta value at every positive even integer is irrational. -/
theorem irrational_riemannZeta_two_mul_nat {m : ℕ} (hm : 0 < m) :
    Irrational (riemannZeta (2 * (m : ℂ))).re :=
  (transcendental_riemannZeta_two_mul_nat hm).irrational

/-- No nonzero rational polynomial vanishes at the real Riemann zeta value at a positive
even integer. -/
theorem aeval_riemannZeta_two_mul_nat_ne_zero {m : ℕ} (hm : 0 < m) {p : Polynomial ℚ}
    (hp : p ≠ 0) : Polynomial.aeval (riemannZeta (2 * (m : ℂ))).re p ≠ 0 :=
  fun h ↦ hp (transcendental_iff.mp (transcendental_riemannZeta_two_mul_nat hm) p h)
