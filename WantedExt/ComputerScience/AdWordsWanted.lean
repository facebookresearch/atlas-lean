/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Online.AdWords

namespace Cslib.Algorithms.Lean.Online.AdWords

open scoped BigOperators

/-- **The AdWords problem and its fractional relaxation.** On every finite prefix of
queries, budgets are positive and bids nonnegative. A deterministic policy receives only
the observed bid rows; settlement records at most one irrevocable bidder per query.
Truncated spending pays the smaller of the bid and remaining budget. All-or-nothing
spending accepts exactly when the full bid fits, including equality. Revenue is actual
spending, and remaining budgets stay between zero and their initial values.

The offline primal maximizes the bid-weighted allocation over nonnegative fractions
subject to bidder budgets and unit query capacities. Its dual minimizes the budget-weighted
bidder prices plus query prices, with nonnegative prices bounding discounted bids.
Every feasible pair satisfies weak duality, and objective equality is equivalent to the
three complementary-slackness conditions. The bid ratio is the least nonnegative uniform
budget-relative bid bound; this convention gives zero on an empty grid. There is no
small-bid assumption. Finite prefixes allow arbitrary finite horizons and zero bidders.
The matcher adapter reuses `MatchingLowerBound.OnlineMatcher` on positive-bid neighbors.

Sources: A. Mehta, A. Saberi, U. Vazirani and V. Vazirani, "AdWords and Generalized
Online Matching", Journal of the ACM 54(5), 2007; S. Lahaie, D. M. Pennock, A. Saberi
and R. V. Vohra, "Sponsored Search Auctions", in Algorithmic Game Theory,
Cambridge University Press, 2007, §28.4.1. -/
public theorem_wanted Instance.adWords_and_lp_relaxation
    {q b : ℕ} (I : Instance q b) :
    (∀ j, 0 < I.budget j) ∧
    (∀ t j, 0 ≤ I.bid t j) ∧
    (∀ (mode : SpendMode) (A : List (Fin b → ℝ) → Option (Fin b))
        (past future : List (Fin b → ℝ)),
      (run mode A I.budget (past ++ future)).assignments.take past.length =
        (run mode A I.budget past).assignments) ∧
    (∀ (mode : SpendMode) (A : List (Fin b → ℝ) → Option (Fin b))
        (rows : List (Fin b → ℝ)) (row : Fin b → ℝ),
      run mode A I.budget (rows ++ [row]) =
        (run mode A I.budget rows).step mode row (A (rows ++ [row]))) ∧
    (∀ (mode : SpendMode) (A : List (Fin b → ℝ) → Option (Fin b))
        (rows : List (Fin b → ℝ)),
      (∀ row ∈ rows, ∀ j, 0 ≤ row j) →
      let L := run mode A I.budget rows
      L.assignments.length = rows.length ∧
      (∀ j, 0 ≤ L.remaining j ∧ L.remaining j ≤ I.budget j) ∧
      L.revenue = ∑ j, (I.budget j - L.remaining j)) ∧
    (∀ (L : Ledger b) (row : Fin b → ℝ) (j : Fin b),
      L.step .truncated row (some j) =
        ⟨Function.update L.remaining j (L.remaining j - min (row j) (L.remaining j)),
          L.revenue + min (row j) (L.remaining j), L.assignments ++ [some j]⟩ ∧
      (row j ≤ L.remaining j →
        L.step .allOrNothing row (some j) =
          ⟨Function.update L.remaining j (L.remaining j - row j),
            L.revenue + row j, L.assignments ++ [some j]⟩) ∧
      (L.remaining j < row j →
        L.step .allOrNothing row (some j) =
          { L with assignments := L.assignments ++ [none] })) ∧
    (∀ (L : Ledger b) (mode : SpendMode) (row : Fin b → ℝ),
      L.step mode row none = { L with assignments := L.assignments ++ [none] }) ∧
    (∀ (A : MatchingLowerBound.OnlineMatcher b) (rows : List (Fin b → ℝ))
        (row : Fin b → ℝ),
      strategyOfMatcher A (rows ++ [row]) =
        (A.choose (rows.map fun r => (List.finRange b).filter (fun j => 0 < r j))
          ((List.finRange b).filter (fun j => 0 < row j))).filter (fun j => 0 < row j)) ∧
    (∀ x : Fin q → Fin b → ℝ,
      (I.PrimalFeasible x ↔
        (∀ t j, 0 ≤ x t j) ∧
        (∀ j, ∑ t, I.bid t j * x t j ≤ I.budget j) ∧
        (∀ t, ∑ j, x t j ≤ 1)) ∧
      I.primalObjective x = ∑ t, ∑ j, I.bid t j * x t j) ∧
    (∀ (α : Fin b → ℝ) (β : Fin q → ℝ),
      (I.DualFeasible α β ↔
        (∀ j, 0 ≤ α j) ∧ (∀ t, 0 ≤ β t) ∧
        (∀ t j, I.bid t j * (1 - α j) ≤ β t)) ∧
      I.dualObjective α β = (∑ j, I.budget j * α j) + ∑ t, β t) ∧
    (∀ (x : Fin q → Fin b → ℝ) (α : Fin b → ℝ) (β : Fin q → ℝ),
      I.PrimalFeasible x → I.DualFeasible α β →
      I.primalObjective x ≤ I.dualObjective α β ∧
      (I.primalObjective x = I.dualObjective α β ↔
        (∀ j, α j * (I.budget j - ∑ t, I.bid t j * x t j) = 0) ∧
        (∀ t, β t * (1 - ∑ j, x t j) = 0) ∧
        (∀ t j, x t j * (β t - I.bid t j * (1 - α j)) = 0))) ∧
    (∀ R : ℝ, I.bidRatio ≤ R ↔
      0 ≤ R ∧ ∀ t j, I.bid t j ≤ R * I.budget j)

end Cslib.Algorithms.Lean.Online.AdWords
