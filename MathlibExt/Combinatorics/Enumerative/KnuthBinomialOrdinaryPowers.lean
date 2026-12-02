/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein

/-! # Ordinary-power central binomial transforms -/

namespace MetaMathlibExt

open Finset

/-- **Central binomial transform of a polynomial identity with exponents $k$.** Let
$s, n, m, r$ be natural numbers and $f, g : \mathbb{N} \to \mathbb{C}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{k} = \sum_{k=m}^{r} g(k) t^{k}$ for every complex $t$. Then for
every real $v > -1$,

$$
\sum_{k=s}^{n} \frac{f(k)}{2^{k}} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
= \sum_{k=\lfloor (m+1)/2 \rfloor}^{\lfloor r/2 \rfloor} \frac{g(2k)}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{v/2}^{-1},
$$

where $\binom{2k}{k}$ is the central binomial coefficient and otherwise
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 3 (`integers-2026-A19-cor-3`). -/
public theorem sum_gammaBinom_of_poly_identity (s n m r : ℕ) (f g : ℕ → ℂ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ k = ∑ k ∈ Icc m r, g k * t ^ k)
    (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ Icc s n,
        f k / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((m + 1) / 2) (r / 2),
        g (2 * k) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) (v / 2))⁻¹ := by
  have hreflect (t : ℂ) :
      ∑ k ∈ Icc m r, (g k * (-1) ^ k) * (1 + t) ^ k =
        ∑ k ∈ Icc s n, (f k * (-1) ^ k) * t ^ k := by
    have h := (hP (-(1 + t))).symm
    simp only [show 1 + (-(1 + t)) = (-1 : ℂ) * t by ring] at h
    simpa only [show -(1 + t) = (-1 : ℂ) * (1 + t) by ring, mul_pow, mul_assoc] using h
  have cancels (a : ℂ) (k : ℕ) : a * (-1) ^ k * (-1) ^ k = a := by
    rw [mul_assoc, ← mul_pow]
    simp
  have h := sum_neg_one_pow_gammaBinom_of_poly_identity m r s n
    (fun k => g k * (-1) ^ k) (fun k => f k * (-1) ^ k) hreflect v hv
  simpa only [cancels, (even_two_mul _).neg_one_pow, mul_one] using h

end MetaMathlibExt
