/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

namespace WantedExt.Biology.GenerationTimeWanted

/-- **Consequences of exponential growth with a generation time.** In a continuous
population-size or density model, let `I` be a nondegenerate real interval, `t₀ ∈ I` a reference
time, `N₀ > 0` the initial value and `g > 0`, and suppose `N t = N₀ * 2 ^ ((t - t₀) / g)` for
every `t ∈ I` (exponential growth with generation time `g`). Then `N t₀ = N₀`;
`N (t + g) = 2 * N t` whenever `t ∈ I` and `t + g ∈ I`; and `N (t₀ + k * g) = N₀ * 2 ^ k` for
every natural number `k` with `t₀ + k * g ∈ I`. At each `t ∈ I` the real number of generations
`n = (t - t₀) / g` equals `Real.logb 2 (N t / N₀)`, and `g = (t - t₀) / n` when `t₀ < t`.

Source: N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster,
*Microbiology*, OpenStax (2016), Section 9.1, "Generation Time" and "The Log Phase",
https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow.
The continuous formula interpolates the source's discrete law with an arbitrary reference
time. It models balanced exponential growth under fixed conditions; observed integer
cell counts need not vary continuously, and other culture phases are outside this model. -/
public theorem_wanted exponential_growth_generation_time
    (I : Set ℝ) (N : ℝ → ℝ) (t₀ N₀ g : ℝ)
    (hI : Set.OrdConnected I)
    (hI_nondegenerate : ∃ a ∈ I, ∃ b ∈ I, a < b)
    (ht₀ : t₀ ∈ I) (hN₀ : 0 < N₀) (hg : 0 < g)
    (hgrowth : ∀ t ∈ I, N t = N₀ * (2 : ℝ) ^ ((t - t₀) / g)) :
    N t₀ = N₀ ∧
      (∀ t : ℝ, t ∈ I → t + g ∈ I → N (t + g) = 2 * N t) ∧
      (∀ k : ℕ, t₀ + (k : ℝ) * g ∈ I →
        N (t₀ + (k : ℝ) * g) = N₀ * (2 : ℝ) ^ k) ∧
      (∀ t ∈ I, ∃ n : ℝ,
        n = (t - t₀) / g ∧
          n = Real.logb 2 (N t / N₀) ∧
          (t₀ < t → g = (t - t₀) / n))

end WantedExt.Biology.GenerationTimeWanted
