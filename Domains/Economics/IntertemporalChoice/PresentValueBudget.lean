/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.DatedCashFlow
public import Domains.Economics.IntertemporalChoice.EulerEquation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The two-period present-value budget constraint

A household consumes `c 0`, `c 1` out of incomes `y 0`, `y 1` and holds the asset `a`
(saving if positive, borrowing if negative): `c 0 + a = y 0` and `c 1 = (1 + r) a + y 1`.
Eliminating `a` gives the present-value budget constraint, stated with the FI01 present
value over the dates `0, 1`.

## Main results

* `MathlibExt.Economics.IntertemporalChoice.exists_asset_iff_presentValue_eq`: some asset
  holding finances the plan iff consumption and income have equal present values.
* `MathlibExt.Economics.IntertemporalChoice.presentValue_budget_iff`: the scalar budget
  `c₀ + c₁ / (1 + r) = y₀ + y₁ / (1 + r)` is the MA04.T02 budget line
  `c₁ = secondPeriodConsumption r y₀ y₁ c₀`.

Only `1 + r ≠ 0` is assumed; no borrowing limit is part of the budget identity.

## References

MIT 14.05 Intermediate Macroeconomics (consumption). Atlas roadmap target MA04.T01.
-/

@[expose] public section

namespace MathlibExt.Economics.IntertemporalChoice

open MathlibExt.Economics.Finance

/-- Clearing a common nonzero denominator `d`: `a + b / d = a' + b' / d` holds exactly when
`d * a + b = d * a' + b'`. -/
private lemma add_div_eq_add_div_iff {d a b a' b' : ℝ} (hd : d ≠ 0) :
    a + b / d = a' + b' / d ↔ d * a + b = d * a' + b' := by
  rw [add_div_eq_mul_add_div _ _ hd, add_div_eq_mul_add_div _ _ hd, div_left_inj₀ hd]
  constructor <;> intro h <;> linear_combination h

/-- Eliminating the asset holding: for `1 + r ≠ 0`, a two-date consumption plan `c` is financed by
some asset holding `a` (date-0 budget `c 0 + a = y 0`, date-1 budget
`c 1 = (1 + r) a + y 1`) exactly when the present value of consumption equals the
present value of income at the rate `r` (Atlas roadmap MA04.T01). -/
theorem exists_asset_iff_presentValue_eq {r : ℝ} {c y : ℕ → ℝ} (h1r : 1 + r ≠ 0) :
    (∃ a : ℝ, c 0 + a = y 0 ∧ c 1 = (1 + r) * a + y 1) ↔
      presentValue (discountFactor r) (Finset.range 2) c =
        presentValue (discountFactor r) (Finset.range 2) y := by
  -- Expand the two-date present value with `Finset.sum_range_succ`.
  have hPV : ∀ f : ℕ → ℝ, presentValue (discountFactor r) (Finset.range 2) f
      = f 0 + ((1 + r) ^ 1)⁻¹ * f 1 := by
    intro f
    unfold presentValue discountFactor
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  rw [hPV, hPV, pow_one, inv_mul_eq_div, inv_mul_eq_div, add_div_eq_add_div_iff h1r]
  constructor
  · rintro ⟨a, h0, h1⟩
    linear_combination (1 + r) * h0 + h1
  · intro h
    exact ⟨y 0 - c 0, by ring, by linear_combination h⟩

/-- For `1 + r ≠ 0`, the two-period present-value budget `c₀ + c₁ / (1 + r) = y₀ + y₁ / (1 + r)`
is the
binding budget line `c₁ = secondPeriodConsumption r y₀ y₁ c₀` of MA04.T02. -/
theorem presentValue_budget_iff {r y₀ y₁ c₀ c₁ : ℝ} (h1r : 1 + r ≠ 0) :
    c₀ + c₁ / (1 + r) = y₀ + y₁ / (1 + r) ↔ c₁ = secondPeriodConsumption r y₀ y₁ c₀ := by
  rw [add_div_eq_add_div_iff h1r]
  unfold secondPeriodConsumption
  constructor <;> intro h <;> linear_combination h

end MathlibExt.Economics.IntertemporalChoice
