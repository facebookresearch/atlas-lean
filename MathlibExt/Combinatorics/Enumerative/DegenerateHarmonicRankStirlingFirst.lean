/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRiordan
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Degenerate harmonic rank sums and first-kind Stirling numbers

For real `λ, α > 0` and natural `n ≥ 1`, the exponential-weighted sum of harmonic numbers of
rank `i - 1` equals the triangular sum of signed, scaled first-kind Stirling numbers. Rescale
`log_λ(1 + t)` by `-1 / α` and negate to obtain the harmonic-term series. Its `i`th power starts
in degree at least `i`, so the rank sum can be read in order of coefficient degree instead of rank.

## References

* Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
  Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, pp. 1–12,
  Theorem 7 (p. 9). https://math.colgate.edu/~integers/y41/y41.pdf
* The paper credits the rank definition and the Stirling generating functions in Equation (8)
  to work including Ömer Duran, Neşe Ömür and Sibel Koparal, *On generalized degenerate harmonic
  numbers*, Indian J. Pure Appl. Math. (2025), https://doi.org/10.1007/s13226-025-00800-x;
  D. S. Kim and T. Kim, *A note on a new type of degenerate Bernoulli numbers*, Russ. J. Math.
  Phys. 27 (2020), pp. 227–235; T. Kim and D. S. Kim, *Degenerate r-associated Stirling Numbers*,
  arXiv:2206.10194v1 (2022); and T. Kim and D. S. Kim, *Some Identities on Truncated Polynomials
  Associated with Degenerate Bell Polynomials*, Russian Journal of Mathematical Physics 28(3)
  (2021), pp. 342–355. https://doi.org/10.1134/S1061920821030079
-/

namespace MetaMathlibExt

open Finset PowerSeries

/-- **Normalized coefficients of powers of the degenerate logarithm.** For real $\lambda$ and
natural $n,k$, the coefficient of $t^n$ in $\log_\lambda(1+t)^k/k!$ is $S_{1,\lambda}(n,k)/n!$.
The logarithm has zero constant term and coefficients $\binom{\lambda}{m}/\lambda$ for $m>0$,
with division by zero read as zero.

Source: Duran, Ömür and Koparal, INTEGERS 24 (2024), Article A41, Equation (8). -/
public theorem degenerateStirlingFirst_div_factorial (lam : ℝ) (n k : ℕ) :
    degenerateStirlingFirst lam n k / n.factorial =
      coeff n ((mk fun m => if m = 0 then 0 else Ring.choose lam m / lam) ^ k) / k.factorial := by
  rw [degenerateStirlingFirst]
  field_simp [Nat.factorial_ne_zero]

/-- **Degenerate harmonic numbers of rank and degenerate Stirling numbers of the first kind.** Let
$\lambda > 0$ and $\alpha > 0$ be real and let $n \ge 1$ be a natural number. Write
$(1)_{k,\lambda} = 1 \cdot (1 - \lambda) \cdots (1 - (k-1)\lambda)$ for the generalized falling
factorial, $H_\lambda(m, r, \alpha)$ for the generalized degenerate harmonic numbers of rank $r$,
and $S_{1,\lambda}(k, i)$ for the degenerate Stirling numbers of the first kind. Then
$$\sum_{k=1}^{n} \frac{(1)_{k,\lambda}}{k!} H_\lambda(n, k-1, \alpha) =
\sum_{k=1}^{n} \sum_{i=1}^{k} \frac{(-1)^{k+i} (1)_{i,\lambda} S_{1,\lambda}(k, i)}{\alpha^k k!}.$$

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 7
(`integers-2024-A41-thm-7`). -/
public theorem degenerateHarmonicRank_exp_sum_eq_stirlingFirst {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        generalizedFallingFactorial 1 lam k / k.factorial * degenerateHarmonicRank lam α n (k - 1) =
      ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 lam i * degenerateStirlingFirst lam k i /
          (α ^ k * k.factorial) := by
  let L := mk (degenerateHarmonicTerm lam α)
  let U := mk fun k => if k = 0 then 0 else Ring.choose lam k / lam
  have hL : L = -rescale (-1 / α) U := by
    ext k
    simp only [L, U, coeff_mk, map_neg, coeff_rescale, degenerateHarmonicTerm]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      rw [div_pow, pow_succ (-1 : ℝ)]
      field_simp [hlam.ne', hα.ne']
  have hL₀ : constantCoeff L = 0 := by simp [L, degenerateHarmonicTerm_zero]
  have hcoeff (i k : ℕ) :
      generalizedFallingFactorial 1 lam i / i.factorial * coeff k (L ^ i) =
        (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 lam i * degenerateStirlingFirst lam k i /
          (α ^ k * k.factorial) := by
    have hStirling : coeff k (U ^ i) / i.factorial =
        degenerateStirlingFirst lam k i / k.factorial :=
      (degenerateStirlingFirst_div_factorial lam k i).symm
    rw [hL, show -rescale (-1 / α) U = C (-1) * rescale (-1 / α) U by simp,
      mul_pow, ← map_pow C, coeff_C_mul, ← map_pow (rescale (-1 / α)), coeff_rescale,
      div_pow, pow_add]
    calc
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ i * generalizedFallingFactorial 1 lam i / α ^ k) *
          (coeff k (U ^ i) / i.factorial) := by ring
      _ = _ := by rw [hStirling]; ring
  have hrank (i : ℕ) (hi : i ∈ Icc 1 n) :
      degenerateHarmonicRank lam α n (i - 1) = ∑ k ∈ Icc i n, coeff k (L ^ i) := by
    have hi₁ := (mem_Icc.mp hi).1
    rw [degenerateHarmonicRank, Nat.sub_add_cancel hi₁]
    change (∑ k ∈ range (n + 1), coeff k (L ^ i)) = _
    symm
    refine sum_subset (fun k hk => mem_range_succ_iff.mpr (mem_Icc.mp hk).2) ?_
    intro k hk hk'
    have hki : k < i := by
      by_contra! h
      exact hk' (mem_Icc.mpr ⟨h, mem_range_succ_iff.mp hk⟩)
    exact nat_le_order_iff.mp (le_order_pow_of_constantCoeff_eq_zero i hL₀) k hki
  calc
    _ = ∑ i ∈ Icc 1 n, ∑ k ∈ Icc i n,
        (-1 : ℝ) ^ (k + i) * generalizedFallingFactorial 1 lam i * degenerateStirlingFirst lam k i /
          (α ^ k * k.factorial) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hrank i hi, mul_sum]
      exact sum_congr rfl fun k _ => hcoeff i k
    _ = _ := by
      have houter : Icc 1 n = Ico 1 (n + 1) := by
        rw [Nat.Ico_succ_right_eq_insert_Ico hn, insert_right_Ico hn]
      have hI (a b : ℕ) : Icc a b = Ico a (b + 1) := (Ico_succ_right_eq_Icc a b).symm
      simp_rw [houter, hI]
      exact sum_Ico_Ico_comm 1 (n + 1) _

end MetaMathlibExt
