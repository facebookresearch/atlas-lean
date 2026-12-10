/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-- **The weakly correlated moment bound is sharp up to a logarithm.** There are absolute
constants `κ > 0` and `c > 0` such that for every `n` and all `M, β ≥ 0` there are i.i.d.
Rademacher signs and functions `g i` satisfying the three hypotheses of
`ProbabilityTheory.eLpNorm_sum_le_of_weakly_correlated` (conditional bound `M`, conditional
mean zero given the other coordinates, bounded differences `β` off the diagonal) with
`c * (p * n * β + M * √(p * n)) ≤ ‖∑ i, g i‖ₚ` for every real `κ ≤ p ≤ n`.

The signs are modelled by `Fin 2`-valued coordinates with fair-coin marginals
(`μ i {0} = μ i {1} = 1 / 2`, so relabelling `0 ↦ -1` and `1 ↦ 1` gives `{-1, 1}`-valued
Rademacher variables); independence is represented by `Measure.pi μ`, and the three
hypotheses are stated exactly as in `ProbabilityTheory.eLpNorm_sum_le_of_weakly_correlated`.
The constant `c` makes the `≳` of the source precise. Measurability and integrability of
each `g i` make the conditional expectations meaningful. The norm bound is stated with
`eLpNorm`, as in the upper bound.

This is sharpness of the auxiliary moment inequality only; it says nothing about optimality
of the high-probability generalization bound for uniformly stable algorithms.

Source: O. Bousquet, Y. Klochkov and N. Zhivotovskiy,
[*Sharper Bounds for Uniformly Stable Algorithms*](https://arxiv.org/abs/1910.07833),
COLT 2020, Proposition 9. -/
theorem_wanted exists_eLpNorm_sum_ge_of_weakly_correlated :
    ∃ (κ : ℝ), 0 < κ ∧ ∃ (c : ℝ), 0 < c ∧
      ∀ (n : ℕ) (M β : ℝ), 0 ≤ M → 0 ≤ β →
        ∃ (μ : Fin n → Measure (Fin 2)) (g : Fin n → (Fin n → Fin 2) → ℝ),
          (∀ i, IsProbabilityMeasure (μ i)) ∧
          (∀ i, μ i {0} = ENNReal.ofReal (1 / 2) ∧ μ i {1} = ENNReal.ofReal (1 / 2)) ∧
          (∀ i, Measurable (g i)) ∧
          (∀ i, Integrable (g i) (Measure.pi μ)) ∧
          (∀ i, ∀ᵐ x ∂Measure.pi μ,
            |condExp (MeasurableSpace.comap (fun z : Fin n → Fin 2 => z i) inferInstance)
              (Measure.pi μ) (g i) x| ≤ M) ∧
          (∀ i,
            condExp (MeasurableSpace.comap
              (fun z : Fin n → Fin 2 => fun j : {j : Fin n // j ≠ i} => z j) inferInstance)
              (Measure.pi μ) (g i) =ᵐ[Measure.pi μ] 0) ∧
          (∀ i j : Fin n, j ≠ i → ∀ x y,
            |g i (Function.update x j y) - g i x| ≤ β) ∧
          ∀ (p : ℝ), κ ≤ p → p ≤ (n : ℝ) →
            ENNReal.ofReal (c * (p * (n : ℝ) * β + M * Real.sqrt (p * (n : ℝ)))) ≤
              eLpNorm (fun x => ∑ i, g i x) (ENNReal.ofReal p) (Measure.pi μ)

end ProbabilityTheory

end
