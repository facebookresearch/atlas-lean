/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Approximate maximin-share allocations
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **Approximate and exact maximin-share allocations.** For a nonempty finite set of agents
and a finite set of indivisible goods, let $v_i$ be the additive valuation obtained by summing
agent $i$'s values for individual goods. Let $\mu_i$ be the greatest value that $i$ can secure
for the least valuable bundle in a partition into one bundle per agent. An allocation assigns
every good to one agent; bundles, or the entire set of goods, may be empty.

The first predicate holds for a factor $\alpha$ and allocation $X$ exactly when all item values
are nonnegative, $0 < \alpha \le 1$, and $v_i(X_i) \ge \alpha\mu_i$ for every agent $i$.
The second predicate, exact maximin-share fairness, is the first at $\alpha = 1$.

Source: D. Kurokawa, A. D. Procaccia and J. Wang, *Fair Enough: Guaranteeing Approximate Maximin
Shares*, J. ACM 65(2) (2018), §1.1, pp. 8:2–8:3. The approximation factors here are restricted
to $(0,1]$. -/
def alphaMMSPredicates {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] [DecidableEq ι] [Nonempty ι] (v : ι → γ → ℝ) :
    { P : (ℝ → (γ → ι) → Prop) × ((γ → ι) → Prop) //
      (∀ (α : ℝ) (A : γ → ι), P.1 α A ↔
        (∀ i g, 0 ≤ v i g) ∧ (0 < α ∧ α ≤ 1) ∧
          ∀ i, α * maximinShare v i ≤ value v A i) ∧
      (∀ (A : γ → ι), P.2 A ↔ P.1 1 A) } :=
  let approx (α : ℝ) (A : γ → ι) :=
    (∀ i g, 0 ≤ v i g) ∧ (0 < α ∧ α ≤ 1) ∧ ∀ i, α * maximinShare v i ≤ value v A i
  ⟨(approx, approx 1), fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

end MathlibExt.GameTheory.FairDivision.Indivisible
