/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.Stability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Feldman–Vondrák high-probability stability bound -/

@[expose] public section

open MeasureTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Feldman–Vondrák high-probability generalization bound.** There is a universal constant
`C > 0` such that, for every positive sample size `n`, confidence `δ ∈ (0, 1)` and stability
parameter `γ ≥ 0`, a `γ`-uniformly stable algorithm with loss in `[0, 1]` satisfies
`|R(A S) - R̂_S(A S)| ≤ C (γ log(n) log(e n / δ) + √(log(e / δ) / n))`
with probability at least `1 - δ` over an i.i.d. sample `S`.

The constant is independent of the example and predictor spaces, sample size, distribution,
loss, algorithm, stability parameter and confidence. The confidence logarithms are written as
`log(e / δ) = 1 + log(1 / δ)` and `log(e n / δ) = 1 + log(n / δ)`.
Joint measurability of `(S, z) ↦ L (A S) z` is made explicit so the risks and probability event
are measurable. The algorithm is represented by its deterministic loss profile; for an
internally randomized algorithm this can be its expected loss over internal randomness.

Source: V. Feldman and J. Vondrák, *High Probability Generalization Bounds for Uniformly
Stable Algorithms with Nearly Optimal Rate*, COLT 2019, arXiv:1902.10710v2, Theorem 1.1. Its
display writes the ordinary logarithms `log(n / δ)` and `log(1 / δ)`, whose sampling term
tends to zero as `δ` tends to one; the closing estimate of its proof in Section 3, after
Theorems 3.6 and 3.7, keeps `ln(5 n³ / δ)` and `ln(4 / δ)`, which gives the rate above for
every `δ ∈ (0, 1)` up to a universal constant. The confidence-logarithm convention follows
O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
Algorithms*, COLT 2020, Section 2.1. -/
theorem_wanted feldmanVondrak_highProbability_generalization :
    ∃ C : ℝ, 0 < C ∧
      ∀ (𝒵 H : Type*) [MeasurableSpace 𝒵] (n : ℕ) [NeZero n]
        (ν : Measure 𝒵) [IsProbabilityMeasure ν] (L : H → 𝒵 → ℝ)
        (A : (Fin n → 𝒵) → H) (γ δ : ℝ)
        (hγ : 0 ≤ γ) (hδ : δ ∈ Set.Ioo 0 1)
        (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => L (A p.1) p.2)
        (hbdd : ∀ S z, L (A S) z ∈ Set.Icc 0 1)
        (hstab : IsUniformlyStable L A γ),
        1 - δ ≤ (Measure.pi fun _ : Fin n => ν).real
          {S | |risk L ν (A S) - empiricalRisk L S (A S)| ≤
            C * (γ * Real.log (n : ℝ) * (1 + Real.log ((n : ℝ) / δ)) +
              Real.sqrt ((1 + Real.log (1 / δ)) / (n : ℝ)))}

end CSLibExt.MachineLearning.GeneralizationBounds

end
