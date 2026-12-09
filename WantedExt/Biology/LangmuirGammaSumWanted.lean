/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public noncomputable section

namespace WantedExt.Biology.LangmuirGammaSumWanted

open Filter MeasureTheory
open scoped BigOperators Topology

/-- **Rescaled Gamma-sum asymptotic for Langmuir birth-death weights.** For
`α > 0` and `β > 0`, let `N₀ ≥ 1` and let `α_seq : ℕ → ℝ` be non-increasing on
`N ≥ N₀` with `α ≤ α_seq N`, `α_seq N → α`, and
`(α_seq N - α) * log N → 0`, and let `β_seq : ℕ → ℝ` satisfy `β_seq N → β`.
Then `N ^ (-α_seq N) * ∑ k ∈ Finset.range (N + 1),
Real.Gamma (α_seq N + k) / k ! * (1 - β_seq N / N) ^ k` tends to
`∫ x in (0 : ℝ)..1, x ^ (α - 1) * Real.exp (-β * x)`, and that integral equals
`β ^ (-α) * ∫ s in (0 : ℝ)..β, s ^ (α - 1) * Real.exp (-s)`, the scaled lower
incomplete gamma function. `Real.Gamma` is the Euler gamma function; the
sequences are modelled on all of `ℕ` with hypotheses above `N₀`, the finite
prefix being irrelevant to the limits.

Source: Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for
hybridization reactions on oligonucleotide microarrays", Journal of Multivariate
Analysis 99(9) (2008), 2082-2095,
https://doi.org/10.1016/j.jmva.2008.02.014; Section 3 (Lemma 2) as verified in
the authors' manuscript arXiv:0802.1192v1 (2008),
https://doi.org/10.48550/arXiv.0802.1192. -/
theorem_wanted langmuir_gamma_sum_asymptotic
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀)
    (α_seq β_seq : ℕ → ℝ)
    (hα_mono : ∀ N, N₀ ≤ N → α_seq (N + 1) ≤ α_seq N)
    (hα_ge : ∀ N, N₀ ≤ N → α ≤ α_seq N)
    (hα_lim : Tendsto α_seq atTop (𝓝 α))
    (hα_rate : Tendsto (fun N => (α_seq N - α) * Real.log N) atTop (𝓝 0))
    (hβ_lim : Tendsto β_seq atTop (𝓝 β)) :
    Tendsto
      (fun N : ℕ => (N : ℝ) ^ (-α_seq N) *
        ∑ k ∈ Finset.range (N + 1),
          Real.Gamma (α_seq N + k) / (Nat.factorial k : ℝ) *
            (1 - β_seq N / N) ^ k)
      atTop
      (𝓝 (∫ x in (0 : ℝ)..1, x ^ (α - 1) * Real.exp (-β * x))) ∧
    (∫ x in (0 : ℝ)..1, x ^ (α - 1) * Real.exp (-β * x)) =
      β ^ (-α) * (∫ s in (0 : ℝ)..β, s ^ (α - 1) * Real.exp (-s))

end WantedExt.Biology.LangmuirGammaSumWanted
