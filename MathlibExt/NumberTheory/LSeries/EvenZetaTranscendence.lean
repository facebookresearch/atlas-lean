/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.PiTranscendence

/-!
# Transcendence of positive even zeta values

Euler's formula expresses each positive even zeta value as a nonzero rational multiple
of a power of `Real.pi`. The transcendence of `Real.pi` follows from Hermite–Lindemann
and `Complex.exp_pi_mul_I`.
-/

private theorem exists_riemannZeta_two_mul_nat_eq_rat_mul_pi_pow {m : ℕ} (hm : 0 < m) :
    ∃ c : ℚ, riemannZeta (2 * (m : ℂ)) = (c : ℂ) * (Real.pi : ℂ) ^ (2 * m) := by
  let c : ℚ := (-1) ^ (m + 1) * 2 ^ (2 * m - 1) * bernoulli (2 * m) / (2 * m).factorial
  refine ⟨c, ?_⟩
  rw [riemannZeta_two_mul_nat (ne_of_gt hm)]
  unfold c
  push_cast
  ring

public section

/-- For every positive natural number `m`, the real part of the Riemann zeta value at `2 * m`
is transcendental over `ℚ`. Euler's even zeta formula and Lindemann's transcendence of `π`
give this conclusion.

F. Lindemann, [*Ueber die Zahl π*](https://doi.org/10.1007/BF01446522),
*Mathematische Annalen* 20 (1882), 213–225. See also Fischler, Sprang and Zudilin,
[*Many odd zeta values are irrational*](https://doi.org/10.1112/S0010437X1900722X),
*Compositio Mathematica* 155 (2019), 938–952, introduction, p. 938. -/
theorem transcendental_riemannZeta_two_mul_nat {m : ℕ} (hm : 0 < m) :
    Transcendental ℚ (riemannZeta (2 * (m : ℂ))).re := by
  have hpos : 1 < (2 * (m : ℝ)) := by
    exact_mod_cast (show 1 < 2 * m by omega)
  have harg : ((2 * (m : ℝ) : ℝ) : ℂ) = 2 * (m : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have hgt : 1 < (2 * (m : ℂ)).re := by
    rw [← harg, Complex.ofReal_re]
    exact hpos
  have him : (riemannZeta (2 * (m : ℂ))).im = 0 := by
    rw [← harg]
    exact riemannZeta_im_eq_zero_of_one_lt hpos
  have hreal := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)
  refine (transcendental_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mp ?_
  change Transcendental ℚ ((riemannZeta (2 * (m : ℂ))).re : ℂ)
  rw [hreal]
  obtain ⟨c, hformula⟩ := exists_riemannZeta_two_mul_nat_eq_rat_mul_pi_pow hm
  have hc : (c : ℂ) ≠ 0 := by
    intro hc
    exact riemannZeta_ne_zero_of_one_lt_re hgt (by rw [hformula, hc, zero_mul])
  intro h
  rw [hformula] at h
  have hpow : IsAlgebraic ℚ ((Real.pi : ℂ) ^ (2 * m)) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hc) (isAlgebraic_ratCast ℚ c) h
  have hpi : Transcendental ℚ (Real.pi : ℂ) :=
    (transcendental_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mpr transcendental_pi
  exact hpi (hpow.of_pow (by omega))

/-- The real Riemann zeta value at every positive even integer is irrational. -/
theorem irrational_riemannZeta_two_mul_nat {m : ℕ} (hm : 0 < m) :
    Irrational (riemannZeta (2 * (m : ℂ))).re :=
  (transcendental_riemannZeta_two_mul_nat hm).irrational
