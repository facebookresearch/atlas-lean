/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consequences of exponential growth with a generation time

In a continuous population-size or density model, let `I` be a nondegenerate real interval
(`Set.OrdConnected` with two distinct points), `t₀ ∈ I` a reference time, `N₀ > 0` the initial
value and `g > 0` the generation time, and suppose `N t = N₀ * 2 ^ ((t - t₀) / g)` for every
`t ∈ I`. Then `N t₀ = N₀`; `N (t + g) = 2 * N t` whenever `t ∈ I` and `t + g ∈ I`;
`N (t₀ + k * g) = N₀ * 2 ^ k` for every natural number `k` with `t₀ + k * g ∈ I`; and at each
`t ∈ I` the real number of generations `n = (t - t₀) / g` equals `Real.logb 2 (N t / N₀)`, with
`g = (t - t₀) / n` when `t₀ < t`. The proof evaluates the growth law at each point: the
doubling step rewrites the exponent as `(t - t₀) / g + 1` and splits `2 ^ (x + 1)`; the discrete
law reduces the exponent to `k` and turns the real power into a monoid power; the logarithm
identity cancels `N₀` and applies `Real.logb_rpow`; the inversion of `n` clears denominators.
Each conclusion follows pointwise from the growth law; the order-connectedness and
nondegeneracy of `I` are retained as stated hypotheses.

Sources: N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster,
*Microbiology*, OpenStax (2016), Section 9.1, "Generation Time" and "The Log Phase",
https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow.
-/

@[expose] public section

namespace WantedExt.Biology.GenerationTimeWanted

set_option linter.unusedVariables false in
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
public theorem exponential_growth_generation_time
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
          (t₀ < t → g = (t - t₀) / n)) := by
  have hg' : g ≠ 0 := ne_of_gt hg
  have hN₀' : N₀ ≠ 0 := ne_of_gt hN₀
  have h2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hgrowth t₀ ht₀
    rw [sub_self, zero_div, Real.rpow_zero, mul_one] at h
    exact h
  · intro t ht htg
    have h1 := hgrowth (t + g) htg
    have h2' := hgrowth t ht
    have hexp : (t + g - t₀) / g = (t - t₀) / g + 1 := by
      have hring : t + g - t₀ = (t - t₀) + g := by ring
      rw [hring, add_div, div_self hg']
    rw [hexp, Real.rpow_add h2, Real.rpow_one] at h1
    rw [h2', h1]
    ring
  · intro k hk
    have h := hgrowth _ hk
    have hexp : (t₀ + (k : ℝ) * g - t₀) / g = (k : ℝ) := by
      rw [add_sub_cancel_left]
      exact mul_div_cancel_right₀ _ hg'
    rw [hexp, Real.rpow_natCast] at h
    exact h
  · intro t ht
    refine ⟨(t - t₀) / g, rfl, ?_, ?_⟩
    · have h := hgrowth t ht
      have hdiv : N t / N₀ = (2 : ℝ) ^ ((t - t₀) / g) := by
        rw [h]
        exact mul_div_cancel_left₀ _ hN₀'
      rw [hdiv]
      exact (Real.logb_rpow h2 (by norm_num)).symm
    · intro hlt
      have hsub : t - t₀ ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      field_simp

end WantedExt.Biology.GenerationTimeWanted

namespace Domains.Biology.Microbiology.MicrobialGrowth

/-- **Generation time in exponential growth.** A population model grows exponentially with
generation time `g` when, on a nondegenerate real time interval `I` (`Set.OrdConnected` with two
distinct points) with reference time `t₀ ∈ I`, initial population size or cell density `N₀ > 0`
and `g > 0`, its size `N t` is `N₀ * 2 ^ ((t - t₀) / g)` at every `t ∈ I`. The *generation
time*, also called the population doubling time, is `g`, and `(t - t₀) / g` is the number of
generations relative to `t₀`. The exponent is a real power, so the model interpolates the
source's discrete law `N₀ * 2 ^ n` over whole numbers `n` of generations and allows an arbitrary
reference time; `N` is a population size or density, and the definition makes no claim that
observed integer cell counts vary continuously. It describes balanced exponential growth under
fixed conditions, not every phase of a culture. The consequences of the law, among them
`N t₀ = N₀`, the doubling `N (t + g) = 2 * N t` and the logarithmic form of the generation
count, are `exponential_growth_generation_time` above.

Source: N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster,
*Microbiology*, OpenStax (2016), Section 9.1, "Generation Time" (generation or doubling time,
with the discrete law `Nₙ = N₀ * 2 ^ n`) and "The Log Phase",
https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow. -/
public def HasExponentialGrowthWithGenerationTime (I : Set ℝ) (N : ℝ → ℝ) (t₀ N₀ g : ℝ) : Prop :=
  Set.OrdConnected I ∧ (∃ a ∈ I, ∃ b ∈ I, a < b) ∧ t₀ ∈ I ∧ 0 < N₀ ∧ 0 < g ∧
    ∀ t ∈ I, N t = N₀ * (2 : ℝ) ^ ((t - t₀) / g)

end Domains.Biology.Microbiology.MicrobialGrowth
