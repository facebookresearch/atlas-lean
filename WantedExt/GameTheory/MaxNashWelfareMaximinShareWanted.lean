/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare

/-!
# The maximin share guarantee of maximum Nash welfare is tight (wanted)

The tightness of the bound of `MaxNashWelfareMaximinShare`, stated as wanted: for every number
`n` of agents, no fraction of the maximin share larger than `2 / (1 + √(4n - 3))` is guaranteed
by every maximum Nash welfare allocation, so no constant fraction is.

In the source's instances some allocation gives every agent a positive value, so there the
source's two-stage rule and `IsMaxNashWelfare` agree (`isSourceMaxNashWelfareFor_univ_iff` in
main's `MaxNashWelfareSource`).
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **The maximin share guarantee of maximum Nash welfare is tight.** Let agents have nonnegative
additive valuations, valuing each set $S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$, let
$\mu_i$ be agent $i$'s maximin share, and let maximum Nash welfare allocations be as in
`IsMaxNashWelfare`. Then:
1. for every number $n \ge 1$ of agents and every $\varepsilon > 0$, there are goods and
   valuations of $n$ agents for which every maximum Nash welfare allocation gives some agent $i$
   less than $\left(\frac{2}{1 + \sqrt{4n - 3}} + \varepsilon\right)\mu_i$;
2. hence, for every constant $c > 0$, there are a number of agents, goods and valuations for
   which every maximum Nash welfare allocation gives some agent $i$ less than $c\,\mu_i$: maximum
   Nash welfare is not $c$-MMS for any constant $c > 0$ independent of $n$.

The source proves 1 with $2n - 1$ goods $x, h_2, l_2, \dots, h_n, l_n$. With
$\pi_n = 2/(1 + \sqrt{4n - 3})$ and a small $\varepsilon' > 0$, agent $1$ values $x$ at $1$, every
$h_j$ at $1/\pi_n - \varepsilon'$ and every $l_j$ at $\pi_n - \varepsilon'$, and agent $j \ge 2$
values $h_j$ at $1/(\pi_n + 1)$, $l_j$ at $\pi_n/(\pi_n + 1)$ and the other goods at $0$. The
only maximum Nash welfare allocation gives $x$ to agent $1$ and $h_j$ and $l_j$ to agent $j$, and
agent $1$'s maximin share is at least $1/\pi_n - (n - 1)\varepsilon'$. Item 2 follows from 1, as
$2/(1 + \sqrt{4n - 3})$ tends to $0$.

Source's version: the source states 1 for its maximum Nash welfare solution, which first chooses a
largest set of agents that some allocation makes simultaneously positive and then the largest
product of their values. In its instances some allocation gives every agent a positive value,
and then the two rules agree. It states 2 in words.

Source: I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang, *The
unreasonable fairness of maximum Nash welfare*, ACM Transactions on Economics and Computation
7(3) (2019), Article 12, Theorem 4.1 and the proof of its upper bound (the journal version on the
authors' site, the version read); EC 2016. -/
theorem_wanted isMaxNashWelfare_maximinShare_bound_tight :
    (∀ (n : ℕ) [NeZero n] (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (v : Fin n → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
        ∀ A : Fin m → Fin n, IsMaxNashWelfare v A →
          ∃ i, value v A i < (2 / (1 + √(4 * (n : ℝ) - 3)) + ε) * maximinShare v i) ∧
    ∀ c : ℝ, 0 < c → ∃ (n m : ℕ) (v : Fin (n + 1) → Fin m → ℝ), (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin m → Fin (n + 1), IsMaxNashWelfare v A →
        ∃ i, value v A i < c * maximinShare v i

end MathlibExt.GameTheory.FairDivision.Indivisible
