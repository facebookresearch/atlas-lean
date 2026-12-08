/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Batteries.Util.ProofWanted
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic

/-!
# Mid-sized divisors of binomial coefficients

Erdős Problem 387 asks for an absolute positive constant `c` such that every
nontrivial binomial coefficient `n.choose k` has a divisor `d` in the interval
`(c n, n]`.
-/

namespace MathlibExt.NumberTheory.BinomialMidrangeDivisorWanted

/-- **Erdős Problem 387.** The proposition that there is a real number $c > 0$ such that for all
natural numbers $n$ and $k$ with $1 \le k < n$, the binomial coefficient $\binom{n}{k}$ has a
divisor $d$ with $cn < d \le n$. -/
def conjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ n k : ℕ, 1 ≤ k → k < n →
      ∃ d : ℕ, d ∣ n.choose k ∧ c * (n : ℝ) < (d : ℝ) ∧ d ≤ n

/--
**Negation of Erdős Problem 387.** The negation of `conjecture`, as a statement: there is no real
number $c > 0$ such that for all natural numbers $n$ and $k$ with $1 \le k < n$ the binomial
coefficient $\binom{n}{k}$ has a divisor $d$ with $cn < d \le n$.

Bui, Naprienko, Pratt and Zaharescu (2026, arXiv:2605.21221v3, unrefereed) write in their abstract
that "it is possible to find binomial coefficients $\binom{n}{k}$, where $k$ is small compared to
$n$, such that $\binom{n}{k}$ does not have divisors $\leq n$ close to $n$", "close" meaning "bigger
than a constant times $n$". Their Theorem 1.4 states that for any sufficiently large fixed constant
$k_0$ and any sufficiently small constant $\delta > 0$ "There are infinitely many binomial
coefficients $\binom{n}{k}$ for which $k_0 < k \leq \delta(\log\log n)^{1/2}$ and $\binom{n}{k}$ has
no divisors in the interval" $(n \cdot 241 \log\log k / \log k,\ n]$.

Source: H. M. Bui, S. Naprienko, K. Pratt, A. Zaharescu, Binomial coefficients with divisors
avoiding an interval, arXiv:2605.21221v3 (2026, unrefereed), abstract and Theorem 1.4,
https://arxiv.org/abs/2605.21221v3.
-/
theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.NumberTheory.BinomialMidrangeDivisorWanted
