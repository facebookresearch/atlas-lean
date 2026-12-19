/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Bank investment with a maturity mismatch

Farhi and Tirole's three-date bank model has an entrepreneur with wealth `A > 0` choosing a
constant-returns investment scale at date 0. The project is intact with probability `α`; otherwise
a systemic crisis forces it to be refinanced at date 1. A safe date-1 cash flow and the pledgeable
part of date-2 output provide liquidity for continuation in the crisis state.

`BankMaturityMismatchModel` records the model parameters and their restrictions, and
`BankMaturityMismatchModel.IsFinancingPlan` records the date-0 financing identity and the crisis
refinancing constraint for an investment scale, crisis debt, and continuation scale.

## References

* E. Farhi and J. Tirole, "Collective Moral Hazard, Maturity Mismatch, and Systemic Bailouts",
  *American Economic Review* 102(1):60–93, 2012, Section I.A and Assumptions 1 and 2,
  https://doi.org/10.1257/aer.102.1.60.
-/

@[expose] public section

namespace Domains.Economics.Finance

/-- **Bank investment with a maturity mismatch.** There are dates `0`, `1`, and `2`. A
risk-neutral banking entrepreneur with limited liability and wealth `A > 0` chooses a date-0
investment scale under constant returns to scale. A safe cash flow `π i` accrues at date 1. With
probability `α`, the project is intact and yields `ρ₁ i` at date 1, of which `ρ₀ i` is pledgeable
to investors. With probability `1 - α`, a systemic crisis occurs and the project yields `ρ₁ j`
at date 2, of which `ρ₀ j` is pledgeable, only if it is continued at a scale `j ≤ i` financed at
date 1.

The gross interest rate is one from date 0 to date 1. From date 1 to date 2 it is one without a
crisis and `R ≤ 1` in a crisis. The probability `α` lies in `[0, 1]`, the safe cash-flow rate `π`
is nonnegative, the pledgeable return satisfies `0 ≤ ρ₀ ≤ ρ₁`, and the crisis gross rate `R` is
positive. The source's parameter restrictions are `ρ₁ > 1 - π + 1 - α` and `α + π < 1`.

For a financing plan, short-term debt due at date 1 is `π i` without a crisis and `d i` in a
crisis, where `d ≤ π`; its liquidity ratio is `π - d`. In a crisis the continuation scale satisfies
`j ≤ (π - d) i + ρ₀ j / R`, and outside investors at date 0 lend
`i - A = α (π i + ρ₀ i) + (1 - α) d i`; see `BankMaturityMismatchModel.IsFinancingPlan`.

Source: E. Farhi and J. Tirole, *American Economic Review* 102(1):60–93, 2012,
https://doi.org/10.1257/aer.102.1.60, Section I.A and Assumptions 1 and 2; locators refer to the
authors' manuscript of February 2011 marked as forthcoming in the journal. -/
structure BankMaturityMismatchModel where
  /-- The entrepreneur's date-0 wealth. -/
  A : ℝ
  /-- The probability that the project is intact at date 1. -/
  α : ℝ
  /-- The safe cash-flow rate at date 1. -/
  π : ℝ
  /-- The pledgeable return per unit of the project. -/
  ρ₀ : ℝ
  /-- The total return per unit of the project. -/
  ρ₁ : ℝ
  /-- The date-1-to-date-2 gross interest rate in a crisis. -/
  R : ℝ
  /-- The entrepreneur has positive wealth. -/
  A_pos : 0 < A
  /-- The intact-project probability is nonnegative. -/
  α_nonneg : 0 ≤ α
  /-- The intact-project probability is at most one. -/
  α_le_one : α ≤ 1
  /-- The safe cash-flow rate is nonnegative. -/
  π_nonneg : 0 ≤ π
  /-- The pledgeable return is nonnegative. -/
  ρ₀_nonneg : 0 ≤ ρ₀
  /-- The pledgeable return is at most the total return. -/
  ρ₀_le_ρ₁ : ρ₀ ≤ ρ₁
  /-- The crisis gross interest rate is positive. -/
  R_pos : 0 < R
  /-- The crisis gross interest rate is at most one. -/
  R_le_one : R ≤ 1
  /-- Assumption 1: the project return exceeds `1 - π + 1 - α`. -/
  high_return : 1 - π + (1 - α) < ρ₁
  /-- Assumption 2: `α + π < 1`. -/
  demand_for_liquidity : α + π < 1

namespace BankMaturityMismatchModel

/-- The bank's liquidity ratio `x = π - d` when its crisis-state short-term debt rate is `d`. -/
def liquidityRatio (m : BankMaturityMismatchModel) (d : ℝ) : ℝ :=
  m.π - d

/-- **Financing plan in the bank maturity-mismatch model.** For investment scale `i`, crisis-state
short-term debt rate `d`, and crisis continuation scale `j`, a financing plan has nonnegative
scales, `d ≤ π`, and `j ≤ i`. Refinancing in a crisis is feasible against retained safe cash and
pledgeable date-2 income,
`j ≤ (π - d) i + ρ₀ j / R`. Date-0 outside lending, the investment net of wealth, equals
investors' expected repayment,
`i - A = α (π i + ρ₀ i) + (1 - α) d i`.

Source: E. Farhi and J. Tirole, *American Economic Review* 102(1):60–93, 2012,
https://doi.org/10.1257/aer.102.1.60, Section I.A, the refinancing constraint and borrowing-capacity
formula. -/
def IsFinancingPlan (m : BankMaturityMismatchModel) (i d j : ℝ) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ d ≤ m.π ∧ j ≤ i ∧
    j ≤ (m.π - d) * i + m.ρ₀ * j / m.R ∧
    i - m.A = m.α * (m.π * i + m.ρ₀ * i) + (1 - m.α) * d * i

end BankMaturityMismatchModel

end Domains.Economics.Finance
