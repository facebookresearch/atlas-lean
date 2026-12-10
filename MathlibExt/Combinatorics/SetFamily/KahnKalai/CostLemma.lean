/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Weight
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The `q`-cost lemma

The key double-counting estimate of J. Park and H. T. Pham, *A proof of the Kahn–Kalai
conjecture* (arXiv:2203.17207v2), Lemma 2.1, in the form of B. Park and J. Vondrák,
*A simple proof of the non-uniform Kahn–Kalai conjecture* (arXiv:2306.12576v1), §2.1, Lemma 1,
for a single sampling probability: if `H` is `ℓ`-bounded and `W` is `p`-biased with
`p = 1 - (1 - q) ^ L`, the expected `q`-cost of the minimal fragments of size at least `m` is at
most `Pr[W contains a member of H] * ∑_{j = m}^{ℓ} C(ℓ, j) / L ^ j`.
-/

@[expose] public section

namespace KahnKalai

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The `q`-cost lemma** (Park–Vondrák, Lemma 1). Let $L \ge 1$ be a natural number,
$q \in (0, 1)$, $p = 1 - (1 - q)^L$, and let every member of $H$ have at most $\ell$ elements.
Then
$$\sum_W w_p(W)\, c_q(\mathcal L_m(H, W)) \le
  \Pr_p[W \supseteq S \text{ for some } S \in H] \sum_{j = m}^{\ell} \binom{\ell}{j} L^{-j}.$$ -/
theorem sum_bweight_mul_cost_largeFragments_le (L : ℕ) (hL : 1 ≤ L) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ℓ m : ℕ) (H : Finset (Finset X)) (hH : ∀ S ∈ H, S.card ≤ ℓ) :
    ∑ W, bweight (1 - (1 - q) ^ L) W * cost q (largeFragments m H W) ≤
      upProb (1 - (1 - q) ^ L) H * ∑ j ∈ Icc m ℓ, (ℓ.choose j : ℝ) / (L : ℝ) ^ j := by
  sorry

end KahnKalai
