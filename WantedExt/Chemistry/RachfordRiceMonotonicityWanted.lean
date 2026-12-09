/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Separations.RachfordRiceBalance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Defs

open scoped BigOperators
open Set

namespace WantedExt.Chemistry

/-- For finitely many components in the flash-balance setting, let the feed composition `z`
be nonnegative and normalized and the equilibrium ratios `K` be positive. The Rachford–Rice
function `g` has the displayed derivative on `[0, 1]` and the stated endpoint values.
If a positive-feed component has `K ≠ 1`, its derivative is negative and `g` is strictly
decreasing. An interior root exists exactly when `g 0 > 0` and `g 1 < 0`, equivalently when
both `∑ i, z i * K i > 1` and `∑ i, z i / K i > 1`; any root in `[0, 1]` is unique.
The endpoints are roots exactly when their respective sums equal one. If every positive-feed
component has `K = 1`, `g` vanishes for every real argument (using Lean's total real division),
so every vapour fraction in `[0, 1]` is a root.

Source: M. Adewumi, *Phase Relations in Reservoir Engineering*, LibreTexts, §13.2,
[Objective Function and Newton–Raphson Procedure](https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Phase_Relations_in_Reservoir_Engineering_(Adewumi)/13%3A_Elementary_Vapor-Liquid_Equilibrium_II/13.02%3A_Objective_Function_and_Newton-Raphson_Procedure).
Adewumi §13.2 gives the objective and its Newton update. The source does not prove the
monotonicity, endpoint and uniqueness criteria, or the all-real degenerate case stated here. -/
public theorem_wanted rachford_rice_monotonicity {ι : Type*} [Fintype ι]
    (z K : ι → ℝ) (hz₀ : ∀ i, 0 ≤ z i) (hz : ∑ i, z i = 1)
    (hK : ∀ i, 0 < K i) :
    let g : ℝ → ℝ := fun β => ∑ i, z i * (K i - 1) / (1 + β * (K i - 1))
    let dg : ℝ → ℝ := fun β =>
      -(∑ i, z i * (K i - 1) ^ 2 / (1 + β * (K i - 1)) ^ 2)
    g 0 = (∑ i, z i * K i) - 1 ∧
    g 1 = 1 - ∑ i, z i / K i ∧
    (∀ β ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg β) β) ∧
    ((∃ i, 0 < z i ∧ K i ≠ 1) →
      StrictAntiOn g (Icc (0 : ℝ) 1) ∧
      (∀ β ∈ Icc (0 : ℝ) 1, dg β < 0) ∧
      ((∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔ 0 < g 0 ∧ g 1 < 0) ∧
      ((∃ β ∈ Ioo (0 : ℝ) 1, g β = 0) ↔
        1 < ∑ i, z i * K i ∧ 1 < ∑ i, z i / K i) ∧
      (∀ β₁ ∈ Icc (0 : ℝ) 1, ∀ β₂ ∈ Icc (0 : ℝ) 1,
        g β₁ = 0 → g β₂ = 0 → β₁ = β₂)) ∧
    (g 0 = 0 ↔ ∑ i, z i * K i = 1) ∧
    (g 1 = 0 ↔ ∑ i, z i / K i = 1) ∧
    ((∀ i, 0 < z i → K i = 1) → ∀ β : ℝ, g β = 0)

end WantedExt.Chemistry
