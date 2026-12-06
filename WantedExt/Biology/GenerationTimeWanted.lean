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

/-- In a continuous population-size or density model on a nondegenerate real interval,
exponential growth with positive generation time `g` has the specified initial value,
doubles after `g`, and agrees with the discrete doubling law at whole generations.
At each time the real number of generations is elapsed time divided by `g`, equivalently
the base-two logarithm of relative population; after the reference time it recovers `g`.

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
