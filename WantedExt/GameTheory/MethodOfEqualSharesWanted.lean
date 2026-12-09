/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteeResolute
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

open scoped BigOperators

/-- The supporters of `c` can pay its unit cost from their remaining budgets. -/
def IsMESAffordable {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (b : V → ℝ) (c : C) : Prop :=
  1 ≤ ∑ i, if c ∈ A i then b i else 0

/-- The least nonnegative cap at which the supporters pay exactly one unit. -/
def IsMESPrice {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (b : V → ℝ) (c : C) (ρ : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 ≤ r ∧ (∑ i, if c ∈ A i then min (b i) r else 0) = 1} ρ

/-- One MES round at selected set `W` and balances `b`: `c` is unselected (`c ∉ W`) and
affordable (`IsMESAffordable A b c`), `ρ` is its MES price (`IsMESPrice A b c ρ`), and
`ρ ≤ r` for every unselected affordable candidate `d` and every MES price `r` of `d`, so `c`
minimizes the price over the unselected affordable candidates; ties are allowed. -/
def IsMESStep {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (W : Finset C) (b : V → ℝ)
    (c : C) (ρ : ℝ) : Prop :=
  c ∉ W ∧ IsMESAffordable A b c ∧ IsMESPrice A b c ρ ∧
    ∀ d : C, d ∉ W → IsMESAffordable A b d →
      ∀ r : ℝ, IsMESPrice A b d r → ρ ≤ r

/-- Reachable MES states. The empty selection with every voter's balance equal to `k / |V|`
is reachable; if `(W, b)` is reachable and `IsMESStep A W b c ρ`, then `(insert c W, b')` is
reachable, where `b' i = b i - min (b i) ρ` for each supporter `i` of `c` (`c ∈ A i`) and
`b' i = b i` for every other voter. -/
inductive IsMESRun {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) : Finset C → (V → ℝ) → Prop
  | initial : IsMESRun A k ∅ (fun _ => (k : ℝ) / Fintype.card V)
  | step {W : Finset C} {b : V → ℝ} {c : C} {ρ : ℝ}
      (hRun : IsMESRun A k W b) (hStep : IsMESStep A W b c ρ) :
      IsMESRun A k (insert c W)
        (fun i => b i - if c ∈ A i then min (b i) ρ else 0)

/-- A terminal MES output: `W` is an MES output if there is a balance vector `b` with
`IsMESRun A k W b` (so `(W, b)` is reachable) at which no candidate outside `W` is
affordable. -/
def IsMESOutput {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  ∃ b : V → ℝ, IsMESRun A k W b ∧
    ∀ c : C, c ∉ W → ¬ IsMESAffordable A b c

/-- **Existence and priceability of Method of Equal Shares outputs.** For finite candidates
and a finite, nonempty electorate, approval ballots `A` (possibly empty), and `1 ≤ k ≤ |C|`,
MES starts with no selected candidates and budget `k / |V|` per voter. Each candidate costs one.
A candidate outside the selected set is affordable exactly when its supporters' remaining
budgets sum to at least one. Its price is the least nonnegative `ρ` for which their capped
payments `min (b i) ρ` sum to one. Each round chooses an affordable candidate with minimum
price, adds it, and subtracts these payments from its supporters' budgets. Any minimizing
tie choice is allowed. The rule stops exactly when no unselected candidate is affordable.

A terminal output exists, and every such output has at most `k` members and is priceable
in the sense that `priceableCommittee` specifies: there are a common price `p > 0` and
nonnegative payments from voters to approved candidates such that each voter spends at most
one, each member receives `p`, each non-member receives zero, and the approving voters of each
non-member have combined remaining budget at most `p`. In particular, empty ballots give the
empty output. The nonempty-electorate assumption makes the initial budget division valid.
The voter types, ballots, and committee sets follow `resoluteApprovalCommittee`; MES may
return fewer than `k` candidates.

Sources: D. Peters and P. Skowron, *Proportionality and the Limits of Welfarism*, EC 2020,
arXiv:1911.11747 (Rule X and priceability); D. Peters, G. Pierczyński and P. Skowron,
*Proportional Participatory Budgeting with Additive Utilities*, NeurIPS 2021,
arXiv:2008.13276 (Method of Equal Shares). -/
theorem_wanted exists_isMESOutput_and_priceable
    {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C) :
    (∃ W : Finset C, IsMESOutput A k W) ∧
      ∀ W : Finset C, IsMESOutput A k W →
        W.card ≤ k ∧
        (∃ (p : ℝ) (payment : V → C → ℝ),
          0 < p ∧
          (∀ (i : V) (c : C), 0 ≤ payment i c) ∧
          (∀ i : V, ∑ c : C, payment i c ≤ 1) ∧
          (∀ (i : V) (c : C), c ∉ A i → payment i c = 0) ∧
          (∀ c : C, c ∈ W → ∑ i : V, payment i c = p) ∧
          (∀ c : C, c ∉ W → ∑ i : V, payment i c = 0) ∧
          (∀ c : C, c ∉ W →
            ∑ i ∈ Finset.univ.filter (fun i : V => c ∈ A i),
              (1 - ∑ c' : C, payment i c') ≤ p)) ∧
        ((∀ i, A i = ∅) → W = ∅)

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
