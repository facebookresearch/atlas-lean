/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ReedFrostHousehold
public import MathlibExt.Probability.BinomialPoissonLimit
public import MathlibExt.Probability.BranchingProcess.GaltonWatson

/-!
# Reed–Frost chain-binomial epidemic

In the Reed–Frost epidemic, an infective makes adequate contact with each susceptible with
probability `p`, independently across pairs. If `q = 1 - p`, then each susceptible escapes a
generation containing `i` infectives with probability `q ^ i`, so the number infected in the next
generation among `s` susceptibles has law `Bin(s, 1 - q ^ i)`.

`Domains.Biology.Epidemiology.ReedFrostHousehold.generationsLaw_ofFn` already proves the exact
probability of every finite Reed–Frost chain from an arbitrary initial state as the product of
successive binomial masses; `householdChain_ofFn` specializes it to one index case. The target below
packages that chain law with the mean, mass-action and large-population threshold properties.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal unitInterval

namespace WantedExt.Biology.Epidemiology.ReedFrostChainBinomialWanted

/-- **Chain probabilities, conditional mean and large-population threshold of the Reed–Frost
epidemic.**

For an escape probability `q ∈ [0, 1]`, the probability of a chain of `g` successive generations
from `m i₀` infectives and `s i₀` susceptibles is the product of the successive binomial masses,
with `s (t + 1) = s t - m (t + 1)`.

For `s` susceptibles and `i` infectives, the mean of the next generation `Bin(s, 1 - q ^ i)` is
`s (1 - q ^ i)`. In terms of the adequate-contact probability `p = 1 - q`, this mean is tangent at
`p = 0` to the mass-action term `p s i`.

If success probabilities `p n` tend to zero and `S n * p n → R₀`, then the number of secondary
cases caused by one infective among `S n` susceptibles converges pointwise to the Poisson law of
mean `R₀`. This includes the usual scaling `p n = β / N n` whenever `S n * p n → R₀`. The limiting
early epidemic is the Galton–Watson process with Poisson offspring of mean `R₀`; its survival
probability is positive exactly when `R₀ > 1`.

The chain-probability clause is the already proved theorem
`Domains.Biology.Epidemiology.ReedFrostHousehold.generationsLaw_ofFn`; its one-index-case
specialization is `householdChain_ofFn`.

Sources: H. Abbey, *An examination of the Reed–Frost theory of epidemics*, Human Biology 24 (1952),
201–233; C. I. Siettos and L. Russo, *Mathematical modeling of infectious disease dynamics*,
Virulence 4 (2013), 295–306, Introduction, https://doi.org/10.4161/viru.24041. -/
theorem_wanted reedFrost_chain_binomial_epidemic :
    (∀ (q : I) (m s : ℕ → ℕ) (g i₀ : ℕ),
      (∀ t, i₀ ≤ t → t < i₀ + g → s (t + 1) = s t - m (t + 1)) →
      (Domains.Biology.Epidemiology.ReedFrostHousehold.generationsLaw
        q g (m i₀) (s i₀) (List.ofFn fun j : Fin g => m (i₀ + 1 + j))).toReal =
          ∏ t ∈ Finset.Ico i₀ (i₀ + g), ((s t).choose (m (t + 1)) : ℝ) *
            (1 - (q : ℝ) ^ m t) ^ m (t + 1) *
            ((q : ℝ) ^ m t) ^ (s t - m (t + 1))) ∧
    (∀ (q : I) (s i : ℕ),
      (∫ j : ℕ, (j : ℝ) ∂binomial s (σ (q ^ i))) = (s : ℝ) * (1 - (q : ℝ) ^ i)) ∧
    (∀ (s i : ℕ),
      HasDerivAt (fun p : ℝ => (s : ℝ) * (1 - (1 - p) ^ i)) ((s : ℝ) * i) 0) ∧
    (∀ (S : ℕ → ℕ) (p : ℕ → I) (R₀ : ℝ≥0),
      Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n => (S n : ℝ) * p n) atTop (𝓝 R₀) →
      ∀ k : ℕ, Tendsto (fun n => (binomial (S n) (p n)).real {k}) atTop
        (𝓝 ((poissonMeasure R₀).real {k}))) ∧
    ∀ R₀ : ℝ≥0,
      (0 < 1 - MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure R₀) ↔
        1 < (R₀ : ℝ))

end WantedExt.Biology.Epidemiology.ReedFrostChainBinomialWanted
