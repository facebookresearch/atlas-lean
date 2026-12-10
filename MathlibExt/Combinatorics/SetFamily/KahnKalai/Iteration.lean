/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.CostLemma
public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Numerics

/-!
# The Park–Pham iteration

The proof of B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*
(arXiv:2306.12576v1), §2.2 and §2.3 (`L = 6`), for a single sampling probability, written as an
induction on the number of rounds instead of an argument about a random process: each round
replaces `H` by its small minimal fragments against a fresh `(1 - (1 - q) ^ L)`-biased subset,
halving the bound on set sizes.

* `KahnKalai.cost_mul_one_sub_upProb_le`: after `k` rounds, for a family of sets of size less
  than `2 ^ k`, `c_q(H) (1 - P) ≤ σ_L(k) P`, where `P` is the probability that a
  `(1 - (1 - q) ^ (L k))`-biased subset contains a member of `H`.
* `KahnKalai.half_lt_upProb`: if `H` is `r`-bounded and not `q`-small, a `p`-biased subset with
  `p ≥ 6 q log₂(2r)` contains a member of `H` with probability greater than `1 / 2`.
-/

@[expose] public section

namespace KahnKalai

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The `k`-round estimate.** Let $L \ge 1$ be a natural number, $q \in (0, 1)$, and let every
member of $H$ have at most $2^k - 1$ elements. With $\rho = 1 - (1 - q)^{Lk}$ and
$P = \Pr_\rho[W \supseteq S \text{ for some } S \in H]$,
$$c_q(H)\,(1 - P) \le \sigma_L(k)\, P,$$
where $\sigma_L(k) = \sum_{i < k} \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} L^{-j}$. -/
theorem cost_mul_one_sub_upProb_le (L : ℕ) (hL : 1 ≤ L) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) (H : Finset (Finset X)) (hH : ∀ S ∈ H, S.card ≤ 2 ^ k - 1) :
    cost q H * (1 - upProb (1 - (1 - q) ^ (L * k)) H) ≤
      sigma L k * upProb (1 - (1 - q) ^ (L * k)) H := by
  sorry

/-- **The uniform Park–Pham bound for finite families** (Park–Vondrák, §2.3, `L = 6`). Let
$q \in (0, 1)$, $r \ge 1$, and let every member of $H$ have at most $r$ elements. If
$c_q(H) > 1/2$ ($H$ is not $q$-small) and $6 q \log_2(2r) \le p \le 1$, then a $p$-biased random
subset contains a member of $H$ with probability greater than $1/2$. -/
theorem half_lt_upProb {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℕ} (hr : 1 ≤ r)
    (H : Finset (Finset X)) (hH : ∀ S ∈ H, S.card ≤ r) (hcost : 1 / 2 < cost q H)
    {p : ℝ} (hp : 6 * q * Real.logb 2 (2 * r) ≤ p) (hp1 : p ≤ 1) :
    1 / 2 < upProb p H := by
  sorry

end KahnKalai
