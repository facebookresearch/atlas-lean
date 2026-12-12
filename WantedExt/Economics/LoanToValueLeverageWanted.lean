/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Domains.Economics.TwoPeriodCollateralEconomy

set_option autoImplicit false

@[expose] public noncomputable section

namespace WantedExt.Economics.LoanToValueLeverageWanted

open WantedExt.Economics.TwoPeriodCollateralEconomyWanted

def positiveRatio (a b : ℝ) : Option ℝ :=
  if 0 < b then some (a / b) else none

def salesVolume {H S : Type*} (E : DebtEconomyData H S)
    (A : DebtPlan S E.contracts) : ℝ :=
  ∑' j, max 0 (A.position j)

def credit {H S : Type*} (E : DebtEconomyData H S) (π : E.contracts → ℝ)
    (A : DebtPlan S E.contracts) : ℝ :=
  ∑' j, max 0 (A.position j) * π j

def financingSums {H S : Type*} (E : DebtEconomyData H S) (π : E.contracts → ℝ)
    (A : DebtPlan S E.contracts) : Prop :=
  Summable (fun j => max 0 (A.position j)) ∧
    Summable (fun j => max 0 (A.position j) * π j)

def grossRate {H S : Type*} (E : DebtEconomyData H S) (π : E.contracts → ℝ)
    (j : E.contracts) : Option ℝ :=
  positiveRatio j.val (π j)

def margin {H S : Type*} (E : DebtEconomyData H S) (p : {p : ℝ // 0 < p})
    (π : E.contracts → ℝ) (j : E.contracts) : ℝ :=
  1 - loanToValue p π j

def leverage {H S : Type*} (E : DebtEconomyData H S) (p : {p : ℝ // 0 < p})
    (π : E.contracts → ℝ) (j : E.contracts) : Option ℝ :=
  positiveRatio 1 (margin E p π j)

open Classical in
def sigma {H S : Type*} [Fintype H] (E : DebtEconomyData H S)
    (a : H → DebtPlan S E.contracts) : Option ℝ :=
  if ∀ h, Summable (fun j => max 0 ((a h).position j)) then
    some (∑ h, salesVolume E (a h))
  else none

open Classical in
def assetLoanToValue {H S : Type*} [Fintype H] (E : DebtEconomyData H S)
    (p : {p : ℝ // 0 < p}) (π : E.contracts → ℝ)
    (a : H → DebtPlan S E.contracts) : Option ℝ :=
  if ∀ h, financingSums E π (a h) then
    positiveRatio (∑ h, credit E π (a h)) ((∑ h, salesVolume E (a h)) * p.val)
  else none

open Classical in
def assetDilutedLoanToValue {H S : Type*} [Fintype H] (E : DebtEconomyData H S)
    (p : {p : ℝ // 0 < p}) (π : E.contracts → ℝ)
    (a : H → DebtPlan S E.contracts) : Option ℝ :=
  if ∀ h, Summable (fun j => max 0 ((a h).position j) * π j) then
    positiveRatio (∑ h, credit E π (a h)) ((∑ h, E.initialAsset h) * p.val)
  else none

open Classical in
def investorLoanToValue {H S : Type*} (E : DebtEconomyData H S)
    (p : {p : ℝ // 0 < p}) (π : E.contracts → ℝ)
    (A : DebtPlan S E.contracts) : Option ℝ :=
  if financingSums E π A then
    positiveRatio (credit E π A) (salesVolume E A * p.val)
  else none

open Classical in
def investorDilutedLoanToValue {H S : Type*} (E : DebtEconomyData H S)
    (p : {p : ℝ // 0 < p}) (π : E.contracts → ℝ)
    (A : DebtPlan S E.contracts) : Option ℝ :=
  if Summable (fun j => max 0 (A.position j) * π j) then
    positiveRatio (credit E π A) (A.asset * p.val)
  else none

structure Specification {H S : Type*} (E : DebtEconomyData H S)
    (p : {p : ℝ // 0 < p}) (π : E.contracts → ℝ) where
  grossRate : E.contracts → Option ℝ
  loanToValue : E.contracts → ℝ
  margin : E.contracts → ℝ
  leverage : E.contracts → Option ℝ
  sigma : (H → DebtPlan S E.contracts) → Option ℝ
  assetLoanToValue : (H → DebtPlan S E.contracts) → Option ℝ
  assetDilutedLoanToValue : (H → DebtPlan S E.contracts) → Option ℝ
  investorLoanToValue : DebtPlan S E.contracts → Option ℝ
  investorDilutedLoanToValue : DebtPlan S E.contracts → Option ℝ

/-- **Loan to value and leverage of debt contracts.** In a two-period collateral economy
with debt contracts `E` (see `two_period_collateral_economy`), with asset price `p > 0`,
contract prices `π`, and investor plans `a`, the financing ratios are as follows.

For a contract `j` with promise `j` and price `π j`, the gross interest rate is
`1 + r j = j / π j`, defined when `0 < π j`. The loan to value is
`LTV j = π j / p`, the margin is `m j = 1 - LTV j`, and the leverage is `1 / m j`,
defined when `0 < m j`.

Write `σ h = ∑' j, max 0 (φ h j)` for the contracts investor `h` sells and
`σ = ∑ h, σ h` for total sales. The average loan to value is
`LTV_Y = (∑ h, ∑' j, max 0 (φ h j) * π j) / (σ * p)`, defined when `0 < σ`.
The diluted average loan to value is
`DLTV_Y = (∑ h, ∑' j, max 0 (φ h j) * π j) / ((∑ h, y₀ h) * p)`,
defined when `0 < ∑ h, y₀ h`, where `y₀ h` is investor `h`'s initial asset holding.
For an investor `h`, the investor loan to value is
`LTV_h = (∑' j, max 0 (φ h j) * π j) / (σ h * p)`, defined when `0 < σ h`,
and the diluted investor loan to value is
`DLTV_h = (∑' j, max 0 (φ h j) * π j) / (y h * p)`, defined when `0 < y h`,
where `y h` is `h`'s own asset holding.

Each ratio is `some` of its value when its defining sums are summable and its
denominator is positive, and `none` otherwise. Investors `H` are finite; the contract
menu may be infinite. The diluted average uses the total initial asset endowment while
the diluted investor ratio uses the investor's own holding, as printed in the source.
The source's inequalities comparing average and diluted ratios are results about these
ratios, not defining conditions, and are not stated here.

Source: A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete
characterization", Econometrica 83(6):2191–2229, 2015, https://doi.org/10.3982/ECTA11618,
Section 3.1.3, equation (2) (gross interest rate), and Section 3.1.4, equations (3)–(5)
(loan to value, margin, leverage, average, diluted and investor loans to value), pp. 2199–2200. -/
def_wanted loanToValueLeverage {H S : Type*} [Fintype H] (E : DebtEconomyData H S)
    (p : {p : ℝ // 0 < p}) (π : E.contracts → ℝ) :
    {M : Specification E p π //
      M.grossRate = grossRate E π ∧
      M.loanToValue = loanToValue p π ∧
      M.margin = margin E p π ∧
      M.leverage = leverage E p π ∧
      M.sigma = sigma E ∧
      M.assetLoanToValue = assetLoanToValue E p π ∧
      M.assetDilutedLoanToValue = assetDilutedLoanToValue E p π ∧
      M.investorLoanToValue = investorLoanToValue E p π ∧
      M.investorDilutedLoanToValue = investorDilutedLoanToValue E p π}

end WantedExt.Economics.LoanToValueLeverageWanted
