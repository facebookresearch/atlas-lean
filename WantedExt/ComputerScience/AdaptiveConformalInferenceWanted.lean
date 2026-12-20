/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.SplitConformal
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace MathlibExt.Probability.Statistics

open Filter
open scoped BigOperators Topology

/-- **Long-run coverage of adaptive conformal inference under arbitrary shift.** Let
`0 < α < 1`, `γ > 0`, and `level 1 ∈ [0, 1]`. For arbitrary deterministic observations
`(x t, y t)` at rounds `t ≥ 1`, let `C t (x t) (level t)` be the prediction set and let
`err t = 1[y t ∉ C t (x t) (level t)]`. The prediction set is the whole outcome space when
`level t ≤ 0` and is empty when `level t ≥ 1`. Assume the ACI update
`level (t + 1) = level t + γ * (α - err t)` at every round.

Then `level t ∈ [-γ, 1 + γ]` for every `t ≥ 1`, and for every natural horizon `T ≥ 1`,
`|((∑ t ∈ Finset.Icc 1 T, err t) / T) - α| ≤
(max (level 1) (1 - level 1) + γ) / (γ * T)`.
The empirical miscoverage converges to `α`, and empirical coverage, defined as one minus
empirical miscoverage, converges to `1 - α`. The displayed bound gives rate `O(1 / (γ * T))`
for fixed `α`, `γ`, and initial level. No distributional or exchangeability assumptions
are required. All sequences are indexed by natural numbers, with the first round at `1`.

Source: I. Gibbs and E. J. Candès, *Adaptive conformal inference under distribution shift*,
Advances in Neural Information Processing Systems 34 (NeurIPS 2021), 1660–1672,
Proposition 4.1,
<https://proceedings.neurips.cc/paper/2021/hash/0d441de75945e5acbc865406fc9a2559-Abstract.html>. -/
theorem_wanted adaptiveConformalInference {X Y : Type*} (x : ℕ → X) (y : ℕ → Y)
    (C : ℕ → X → ℝ → Set Y) (level err : ℕ → ℝ) (α γ : ℝ)
    (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ) (hinitial : level 1 ∈ Set.Icc 0 1)
    (herr : ∀ t : ℕ, 1 ≤ t →
      err t = (C t (x t) (level t))ᶜ.indicator (fun _ => (1 : ℝ)) (y t))
    (hfull : ∀ t : ℕ, 1 ≤ t → level t ≤ 0 → C t (x t) (level t) = Set.univ)
    (hempty : ∀ t : ℕ, 1 ≤ t → 1 ≤ level t → C t (x t) (level t) = ∅)
    (hupdate : ∀ t : ℕ, 1 ≤ t → level (t + 1) = level t + γ * (α - err t)) :
    (∀ t : ℕ, 1 ≤ t → level t ∈ Set.Icc (-γ) (1 + γ)) ∧
    (∀ T : ℕ, 1 ≤ T →
      |(∑ t ∈ Finset.Icc 1 T, err t) / (T : ℝ) - α| ≤
        (max (level 1) (1 - level 1) + γ) / (γ * (T : ℝ))) ∧
    Tendsto (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, err t) / (T : ℝ)) atTop (𝓝 α) ∧
    Tendsto (fun T : ℕ => 1 - (∑ t ∈ Finset.Icc 1 T, err t) / (T : ℝ))
      atTop (𝓝 (1 - α))

end MathlibExt.Probability.Statistics
