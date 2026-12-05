/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Chernoff bound for a chance-low synteny index

Under the gene-gain-and-loss null model, a synteny index below
`2k(1-p) - √(-k log δ)` arises with probability at most `δ`, and such a
finding is certifiable only for neighbourhood half-size
`k ≥ -log δ / (4(1-p)²)`. Writing the deficit below the null mean as
`a > 0`, i.e. `δ = exp(-a²/k)`, the bound reads
`Pr(SI < 2k(1-p) - a) ≤ exp(-a²/k)`, strictly decreasing in `a`.
-/

@[expose] public section

namespace WantedExt.Biology.SyntenyIndexWanted

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-- Null-model singular probability `p = |G₁ △ G₂| / (2n)` for common genome size `n`
and symmetric-difference size `s`. With `s ≤ 2n` this lies in `[0, 1]`. -/
noncomputable def singularProb (s n : ℕ) : ℝ := (s : ℝ) / (2 * (n : ℝ))

/-- Synteny index of the null model: `SI = 2k - ∑ Zᵢ`, where each `Zᵢ` marks the `i`-th
of the `2k` neighbours of `g` in `G₁` as singular (`1`) or not (`0`). For Bernoulli `Zᵢ`,
`2k - SI` counts the singular neighbours. -/
def syntenyIndex (k : ℕ) {Ω : Type*} (Z : Fin (2 * k) → Ω → ℝ) (ω : Ω) : ℝ :=
  2 * (k : ℝ) - ∑ i, Z i ω

/-- Low-synteny significance threshold `k/n ⬝ (2n - s) - √(-k ⬝ log δ)`. For `n ≠ 0` this
equals `2k(1-p) - √(-k log δ)` with `p = singularProb s n`. -/
noncomputable def lowThreshold (k n s : ℕ) (δ : ℝ) : ℝ :=
  ((k : ℝ) / (n : ℝ)) * (2 * (n : ℝ) - (s : ℝ)) - Real.sqrt (-(k : ℝ) * Real.log δ)

/-- **Sevillya–Adato–Snir, Lemma 1 (Chernoff bound) and Corollaries 1–2 (neighbourhood
size).** Under the null hypothesis, `g ∈ G₁ ∩ G₂` stays in place and no rearrangement
moves genes around it, so with `|G₁| = |G₂| = n` and `p = |G₁ △ G₂|/(2n)` the `2k`
neighbours of `g` in `G₁` are singular independently with probability `p`, i.e.
`2k - SI ∼ Bin(2k, p)`. For any `δ ∈ (0, 1)`, a synteny index below
`k/n ⬝ (2n - |G₁ △ G₂|) - √(-k log δ)` — i.e. below `2k(1-p) - √(-k log δ)` — arises
from gain and loss alone with probability at most `δ`. Moreover, such a significant low
index is certifiable only if `k ≥ -log δ / (4(1-p)²)`. The significance grows
exponentially as `SI` decreases: at deficit `a > 0` below the null mean, i.e.
`δ = exp(-a²/k)`, the threshold is `2k(1-p) - a` and
`Pr(SI < 2k(1-p) - a) ≤ exp(-a²/k)`, strictly decreasing in `a`.

The `Zᵢ ∈ [0, 1]` and mean-`p` hypotheses generalize the source Bernoulli indicators;
`2k < n` renders the `k ≪ n` circular-genome distinctness of the `2k` neighbours, and
`s ≤ 2n` the shared-size bound giving `p ∈ [0, 1]`.

Source: G. Sevillya, O. Adato, S. Snir, "Detecting horizontal gene transfer:
a probabilistic approach", BMC Genomics 21(Suppl 1) (2020) 106, Definitions and methods,
Lemma 1 (Eqs (1)–(5)), Corollaries 1–2 (Eq (6)) and Observation 2,
https://doi.org/10.1186/s12864-019-6395-5. -/
public theorem_wanted synteny_lowTail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (k n s : ℕ) (δ : ℝ) (Z : Fin (2 * k) → Ω → ℝ)
    (hk : 0 < k) (hn : 0 < n) (hkn : 2 * k < n) (hs : s ≤ 2 * n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_indep : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, μ[Z i] = singularProb s n) :
    (μ.real {ω | syntenyIndex k Z ω < lowThreshold k n s δ} ≤ δ) ∧
      ((0 < lowThreshold k n s δ) →
        (-Real.log δ) / (4 * (1 - singularProb s n) ^ 2) ≤ (k : ℝ)) ∧
      (∀ a : ℝ, 0 < a →
        (lowThreshold k n s (Real.exp (-(a ^ 2) / (k : ℝ))) =
          2 * (k : ℝ) * (1 - singularProb s n) - a ∧
        μ.real {ω | syntenyIndex k Z ω < 2 * (k : ℝ) * (1 - singularProb s n) - a} ≤
          Real.exp (-(a ^ 2) / (k : ℝ)))) ∧
      (∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ < a₂ →
        Real.exp (-(a₂ ^ 2) / (k : ℝ)) < Real.exp (-(a₁ ^ 2) / (k : ℝ)))

end WantedExt.Biology.SyntenyIndexWanted
