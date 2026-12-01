/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRiordan

/-!
# Degenerate Stirling and falling factorial evaluations

The generalized falling factorial is a finite product. The first column of the degenerate
Stirling numbers of the first kind is a single binomial coefficient with a factorial factor.
For nonzero degeneracy parameter, the diagonal of that array is one.

## References

* Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
  Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, pp. 1–12,
  Equations (1), (2), and (8). https://math.colgate.edu/~integers/y41/y41.pdf
-/

namespace MetaMathlibExt

open Finset PowerSeries

/-- **Product formula for the generalized falling factorial.** Over a real or complex scalar
field, $(z\mid\alpha)_n = \prod_{j=0}^{n-1} (z - j\alpha)$, including the empty product at $n=0$. -/
public theorem generalizedFallingFactorial_eq_prod_range {K : Type*} [RCLike K] (z α : K) (n : ℕ) :
    generalizedFallingFactorial z α n = ∏ j ∈ range n, (z - (j : K) * α) := by
  induction n with
  | zero => simp [generalizedFallingFactorial]
  | succ n ih => rw [generalizedFallingFactorial, prod_range_succ, ih]

/-- **First column of the degenerate Stirling array.** For real $\lambda$ and $n > 0$,
$S_{1,\lambda}(n,1)=n!\binom{\lambda}{n}/\lambda$, with division by zero read as zero. -/
public theorem degenerateStirlingFirst_one_right (lam : ℝ) {n : ℕ} (hn : 0 < n) :
    degenerateStirlingFirst lam n 1 = n.factorial * (Ring.choose lam n / lam) := by
  simp [degenerateStirlingFirst, hn.ne']

/-- **Diagonal of the degenerate Stirling array.** If $\lambda$ is real and nonzero, then
$S_{1,\lambda}(n,n)=1$ for every natural number $n$. -/
public theorem degenerateStirlingFirst_self {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degenerateStirlingFirst lam n n = 1 := by
  let U : PowerSeries ℝ := mk fun k => if k = 0 then 0 else Ring.choose lam k / lam
  let V := mk fun k => coeff (k + 1) U
  have hU₀ : constantCoeff U = 0 := by simp [U]
  have hU : U = X * V := by simpa [V, hU₀] using eq_X_mul_shift_add_const U
  have hV : constantCoeff V = 1 := by simp [V, U, hlam]
  have hpow : U ^ n = X ^ n * V ^ n := by rw [hU, mul_pow]
  have h := coeff_X_pow_mul (V ^ n) n 0
  rw [zero_add, coeff_zero_eq_constantCoeff, map_pow, hV, one_pow] at h
  change (n.factorial : ℝ) / n.factorial * coeff n (U ^ n) = 1
  simp [hpow, h, Nat.factorial_ne_zero]

end MetaMathlibExt
