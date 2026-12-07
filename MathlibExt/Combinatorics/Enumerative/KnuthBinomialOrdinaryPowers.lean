/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformEven

/-!
# The ordinary-power central binomial transform

Corollary 3, equation (41) of Adegoke follows from the even-index transform by taking both
exponent functions to be the identity. Its even-index gamma coefficient is the ordinary
central binomial coefficient.
-/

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
  have h := sum_gammaBinom_of_binomial_poly_identity_q_even s n m r f g id id hP
    (fun j _ ↦ even_two_mul j) (fun j _ ↦ odd_two_mul_add_one j) v (by simpa using hv)
  refine h.trans (sum_congr rfl fun k _ ↦ ?_)
  dsimp only [id]
  rw [show ((2 * k : ℕ) : ℂ) / 2 = k by push_cast; ring, gammaBinom_natCast]
  push_cast
  ring

end MetaMathlibExt
