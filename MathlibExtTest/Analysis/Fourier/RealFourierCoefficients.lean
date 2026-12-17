/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.RealFourierCoefficients
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the real Fourier coefficients on a symmetric period

For every half period `L > 0`:

* a constant `c` has the cosine coefficient `a₀ = 2c`, all other cosine coefficients and all sine
  coefficients zero, the partial sums `S_N(t) = c`, and a Fourier series that converges in order
  to `c` at every point;
* `cos (π t / L)` has the cosine coefficient `a₁ = 1`.

For every `L` and every `h`, `b₀ = 0`, the constant term `a₀ / 2` of the Fourier series is the
mean `(1 / (2L)) ∫_{-L}^{L} h`, and with `L = 0` every coefficient is `0`.
-/

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Series.RiemannRearrangementWanted
open MathlibExt.Analysis.Fourier.RealFourierCoefficients

namespace MathlibExtTest.Analysis.Fourier.RealFourierCoefficients

variable {L : ℝ} (hL : 0 < L)

include hL in
private theorem cosCoeff_const_zero (c : ℝ) : cosCoeff L (fun _ => c) 0 = 2 * c := by
  unfold cosCoeff
  simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one,
    intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
  field_simp
  ring

include hL in
private theorem cosCoeff_const_of_ne_zero (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    cosCoeff L (fun _ => c) n = 0 := by
  unfold cosCoeff
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hq : (n : ℝ) * Real.pi / L ≠ 0 := by positivity
  have e : (n : ℝ) * Real.pi / L * L = n * Real.pi := by field_simp
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := Real.cos) hq, integral_cos]
  simp [mul_neg, Real.sin_neg, e, Real.sin_nat_mul_pi]

include hL in
private theorem sinCoeff_const (c : ℝ) (n : ℕ) : sinCoeff L (fun _ => c) n = 0 := by
  unfold sinCoeff
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hq : (n : ℝ) * Real.pi / L ≠ 0 := by positivity
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f := Real.sin) hq, integral_sin]
    simp [mul_neg, Real.cos_neg]

/-- A constant `c` has `a₀ = 2c`, so its constant term `a₀ / 2` is `c`. -/
example (c : ℝ) : cosCoeff L (fun _ => c) 0 = 2 * c :=
  cosCoeff_const_zero hL c

/-- A constant has every sine coefficient zero. -/
example (c : ℝ) (n : ℕ) : sinCoeff L (fun _ => c) n = 0 :=
  sinCoeff_const hL c n

include hL in
private theorem fourierPartialSum_const (c : ℝ) (N : ℕ) (t : ℝ) :
    fourierPartialSum L (fun _ => c) N t = c := by
  unfold fourierPartialSum
  rw [Finset.sum_range_succ']
  have hterm : ∀ n ∈ Finset.range N, fourierSeriesTerm L (fun _ => c) t (n + 1) = 0 := by
    intro n _
    simp [fourierSeriesTerm, cosCoeff_const_of_ne_zero hL c (Nat.succ_ne_zero n),
      sinCoeff_const hL c]
  rw [Finset.sum_eq_zero hterm, zero_add]
  simp [fourierSeriesTerm, cosCoeff_const_zero hL c]

/-- A constant `c` has the partial sums `S_N(t) = c`. -/
example (c : ℝ) (N : ℕ) (t : ℝ) : fourierPartialSum L (fun _ => c) N t = c :=
  fourierPartialSum_const hL c N t

/-- The Fourier series of a constant `c` converges in order to `c` at every point. -/
example (c t : ℝ) : OrderedHasSum (fourierSeriesTerm L (fun _ => c) t) c := by
  rw [orderedHasSum_fourierSeriesTerm_iff]
  simp only [fourierPartialSum_const hL c]
  exact tendsto_const_nhds

/-- `cos (π t / L)` has the cosine coefficient `a₁ = 1`. -/
example : cosCoeff L (fun t => Real.cos (Real.pi * t / L)) 1 = 1 := by
  unfold cosCoeff
  have h1 : ∀ t : ℝ, Real.cos (Real.pi * t / L) * Real.cos (((1 : ℕ) : ℝ) * Real.pi / L * t) =
      Real.cos (Real.pi / L * t) ^ 2 := by
    intro t
    push_cast
    ring_nf
  simp_rw [h1]
  have hq : Real.pi / L ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (f := fun x => Real.cos x ^ 2) hq, integral_cos_sq]
  have e1 : Real.pi / L * -L = -Real.pi := by field_simp
  have e2 : Real.pi / L * L = Real.pi := by field_simp
  rw [e1, e2]
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi, mul_zero, neg_zero, sub_zero, smul_eq_mul]
  field_simp
  ring

/-- For every `L` and `h`, the constant term `a₀ / 2` of the Fourier series is the mean
`(1 / (2L)) ∫_{-L}^{L} h` of `h` over a period. -/
example (L : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    fourierSeriesTerm L h t 0 = 1 / (2 * L) * ∫ x in -L..L, h x := by
  simp only [fourierSeriesTerm, ↓reduceIte, cosCoeff, Nat.cast_zero, zero_mul, zero_div,
    Real.cos_zero, mul_one]
  ring

/-- For every `L` and `h`, the sine coefficient `b₀` is `0`. -/
example (L : ℝ) (h : ℝ → ℝ) : sinCoeff L h 0 = 0 := by
  simp [sinCoeff]

/-- With `L = 0`, division by zero is read as `0`, so every cosine coefficient is `0`. -/
example (h : ℝ → ℝ) (n : ℕ) : cosCoeff 0 h n = 0 := by
  simp [cosCoeff]

#print axioms orderedHasSum_fourierSeriesTerm_iff

end MathlibExtTest.Analysis.Fourier.RealFourierCoefficients
