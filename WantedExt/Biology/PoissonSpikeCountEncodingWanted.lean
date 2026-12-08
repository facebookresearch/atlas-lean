/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.PoissonLikelihood

@[expose] public section

namespace WantedExt.Biology.PoissonSpikeCountEncodingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.PoissonLikelihood
open scoped NNReal

/-- **Poisson spike-count encoding.** For finitely many bins or recording channels, let `Δ i > 0`
be the exposure in seconds and `r s i > 0` the average rate under stimulus `s`. Under the response
law `P s`, assume the natural-number counts `N s i` are independent and have Poisson laws with
means `Δ i * r s i`. Then the probability of every count vector `n` is
`∏ i, poissonLik (Δ i * r s i) (n i)`, where `poissonLik m n = exp (-m) * m ^ n / n!`.

The family `P` specifies response laws given each stimulus; independence is assumed separately
under each `P s`. For bins of one neuron this excludes spike-history effects, and for simultaneous
channels it is an additional conditional-independence assumption. Positive rates keep the
likelihood positive and log scores finite, while still allowing zero observed counts. No
nonemptiness of the finite index type is required.

Sources: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge
University Press, 2014), §10.2.1, Eqs. (10.21)–(10.23),
https://neuronaldynamics.epfl.ch/online/Ch10.S2.html; §11.3.1, Fig. 11.10,
https://neuronaldynamics.epfl.ch/online/Ch11.S3.html. -/
public theorem_wanted poisson_spike_count_likelihood
    (S : Type*) (ι : Type*) [Fintype ι] (Ω : Type*) [MeasurableSpace Ω]
    (P : S → Measure Ω) [∀ s, IsProbabilityMeasure (P s)]
    (Δ : ι → ℝ≥0) (r : S → ι → ℝ≥0)
    (hΔ : ∀ i, 0 < Δ i) (hr : ∀ s i, 0 < r s i)
    (N : S → ι → Ω → ℕ)
    (hPoisson : ∀ s i, HasLaw (N s i) (poissonMeasure (Δ i * r s i)) (P s))
    (hIndependent : ∀ s, iIndepFun (N s) (P s)) :
    ∀ (s : S) (n : ι → ℕ),
      (P s).real {ω | ∀ i, N s i ω = n i} =
        ∏ i, poissonLik ((Δ i : ℝ) * (r s i : ℝ)) (n i)

end WantedExt.Biology.PoissonSpikeCountEncodingWanted
