/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.AlphaMaximinShare

/-!
# Maximin share approximation beyond three quarters (wanted)

Akrami and Garg's existence of complete $\left(\tfrac34 + \tfrac{3}{3836}\right)$-MMS allocations
for nonnegative additive valuations, stated as wanted.

## References

* [H. Akrami, J. Garg, *Breaking the 3/4 Barrier for Approximate Maximin Share*][akrami2023breaking]
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **Maximin share approximation beyond three quarters.** Let $N$ be a finite set of $n \ge 1$
agents and $M$ a finite set of indivisible goods, possibly empty. Agent $i$ values each good $g$
at $v_i(g) \ge 0$ and each set $S \subseteq M$ additively, at $v_i(S) = \sum_{g \in S} v_i(g)$.
Let $\alpha = \tfrac34 + \tfrac{3}{3836}$. Then some complete allocation $A$, which gives every
good to exactly one agent, satisfies $v_i(A_i) \ge \alpha\,\mu_i$ for every agent $i$, where $A_i$
is the set of goods $A$ gives to $i$ and $\mu_i = \max_P \min_{j \in N} v_i(P_j)$ is the maximin
share of $i$, the maximum taken over all allocations $P$ of $M$ to the agents of $N$. Bundles may
be empty.

That is, $A$ is $\alpha$-MMS: it satisfies the first predicate of `alphaMMSPredicates` at
$\alpha$, which also asks that every item value be nonnegative, as assumed, and that
$0 < \alpha \le 1$, which holds since $\alpha = \tfrac{720}{959}$.

Source's version: Theorem 5 states that for every instance with additive valuations and every
factor $\beta \le \tfrac34 + \tfrac{3}{3836}$, the source's algorithm returns a $\beta$-MMS
allocation. Its allocations may leave goods unallocated, and the source does not prove the
complete form, which follows by giving those goods to any agents, as item values are nonnegative.

Source: [H. Akrami, J. Garg, *Breaking the 3/4 Barrier for Approximate Maximin Share*
(Theorem 5)][akrami2023breaking]. -/
public theorem_wanted exists_alphaMMS_allocation_three_quarters_add_three_div_3836
    {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι] [Nonempty ι]
    (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : γ → ι, (alphaMMSPredicates v).val.1 (3 / 4 + 3 / 3836 : ℝ) A

end MathlibExt.GameTheory.FairDivision.Indivisible
