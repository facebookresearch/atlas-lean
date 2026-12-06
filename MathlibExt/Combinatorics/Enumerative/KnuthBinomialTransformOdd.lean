/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformEven

/-!
# The odd-index central binomial transform

Shifting the right-hand summation interval by one turns the even-index transform into the
odd-index transform of Adegoke, Theorem 11, part 1, equation (37).
-/

namespace MetaMathlibExt

open Finset

/-- **Central binomial sums from a polynomial identity: right exponents odd at even indices.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$. Let $s, n, m, r$ be natural numbers, let $f, g$ be
complex-valued functions and $p, q$ natural-number-valued functions on the natural numbers, and
suppose that for every complex $t$,
$$
\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}.
$$
Suppose also that $q(2j)$ is odd whenever $m \le 2j \le r$, and $q(2j+1)$ is even whenever
$m \le 2j+1 \le r$. Then for every complex $v$ with $\operatorname{Re} v > -1$,
$$
\sum_{k=s}^{n} \frac{f(k)}{2^{p(k)}} \binom{2p(k)+v}{(2p(k)+v)/2} \binom{p(k)+v}{v/2}^{-1}
= \sum_{k=\lfloor (m+2)/2 \rfloor}^{\lfloor (r+1)/2 \rfloor} \frac{g(2k-1)}{2^{q(2k-1)}}
\binom{q(2k-1)}{q(2k-1)/2} \binom{(q(2k-1)+v)/2}{v/2}^{-1}.
$$

This is equation (37) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 11, part 1 (`integers-2026-A19-thm-11`). -/
public theorem sum_gammaBinom_of_binomial_poly_identity_q_odd (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (hq_odd : ∀ j, 2 * j ∈ Icc m r → Odd (q (2 * j)))
    (hq_even : ∀ j, 2 * j + 1 ∈ Icc m r → Even (q (2 * j + 1)))
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n,
        f k / 2 ^ p k * gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
          (gammaBinom (p k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((m + 2) / 2) ((r + 1) / 2),
        g (2 * k - 1) / 2 ^ q (2 * k - 1) *
          gammaBinom (q (2 * k - 1)) ((q (2 * k - 1) : ℂ) / 2) *
          (gammaBinom ((q (2 * k - 1) + v) / 2) (v / 2))⁻¹ := by
  apply sum_gammaBinom_of_binomial_poly_identity_q_even s n (m + 1) (r + 1)
    f (fun k => g (k - 1)) p (fun k => q (k - 1)) _ _ _ v hv
  · intro t
    rw [hP t, ← map_add_right_Icc m r 1, sum_map]
    rfl
  · intro j hj
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    have he : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
    rw [he]
    exact hq_even (j - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro j hj
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    simpa using hq_odd j (mem_Icc.mpr ⟨by omega, by omega⟩)

end MetaMathlibExt
