/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Basic

/-!
# Efficient labor allocation along a supply chain
-/

@[expose] public section

namespace WantedExt.Economics.EfficientLaborAllocationWanted

open scoped BigOperators

noncomputable def costDenom (α : ℝ) : ℝ :=
  Real.rpow α α * Real.rpow (1 - α) (1 - α)

noncomputable def supplyLogTerm (α : ℝ) (z lab : ℕ → ℝ) (n : ℕ) : ℝ :=
  (α ^ n) * Real.log (z n * Real.rpow (lab n) (1 - α) / costDenom α)

noncomputable def supplyConsumption (α : ℝ) (z lab : ℕ → ℝ) : ℝ := by
  classical
  exact
    if Summable (supplyLogTerm α z lab) then
      Real.exp (∑' n, supplyLogTerm α z lab n)
    else 0

/-- **Efficient labor allocation along a supply chain.** Let `α ∈ (0, 1)`, let
productivities `z n > 0` satisfy `∑ n, α ^ n * |log (z n)| < ∞`, and let total
labor satisfy `L > 0`. For labor allocations `lab` with `lab n > 0` for all `n`
and `∑' n, lab n ≤ L` (with `Summable lab`, which for positive terms is part of
what the source's `∑ₙ lₙ ≤ l` means), consumption `supplyConsumption α z lab` is
the infinite product `∏ₙ (zₙ labₙ ^ (1 - α) / (α ^ α (1 - α) ^ (1 - α))) ^ αⁿ`
understood through its series of logarithms: the exponential of the log series
when it converges, and `0` when it diverges to `-∞`. The maximum of consumption
over such allocations is `L * ∏' n, (z n) ^ (α ^ n)`, the infinite product being
over `n ≥ 0` with real powers.

Source: E. Oberfield, "A theory of input–output architecture", Econometrica
86(2):559–589, 2018, https://doi.org/10.3982/ECTA10731: Section 2.4, the
planner's problem for a single supply chain after Proposition 1, page 570. -/
theorem_wanted efficientLaborAllocation_maximum
    (α : ℝ) (z : ℕ → ℝ) (L : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hz : ∀ n, 0 < z n)
    (hzsum : Summable fun n => (α ^ n) * |Real.log (z n)|)
    (hL : 0 < L) :
    IsGreatest {y : ℝ | ∃ lab : ℕ → ℝ, (∀ n, 0 < lab n) ∧ Summable lab ∧
      (∑' n, lab n) ≤ L ∧ supplyConsumption α z lab = y}
    (L * ∏' n, Real.rpow (z n) (α ^ n))

end WantedExt.Economics.EfficientLaborAllocationWanted
