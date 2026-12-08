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

/-- **Poisson spike-count encoding model.** An encoding model assigns probabilities to neural
responses conditional on a stimulus. A tuning curve specifies a mean rate; it does not by itself
specify the variability or dependence of the counts.

Let a finite set of bins or recording channels have known exposures $\Delta_i>0$ seconds. Given a
stimulus $s$, suppose the counts $N_i$ are independent Poisson variables with means
$m_i(s)=\Delta_i r_i(s)$, where $r_i(s)>0$ is the average rate in that exposure. For nonnegative
integer counts $n_i$, the model assigns

$$ L_s(n)=\prod_i e^{-m_i(s)}\frac{m_i(s)^{n_i}}{n_i!}. $$

For bins of one neuron this is a model without spike-history effects; for simultaneous channels
conditional independence is an additional assumption. The positive-rate convention keeps log scores
finite, not a requirement on how frequently a real neuron fires.

**Example.** At $20$ spikes/s for $0.05$ s the expected count is $1$, not $20$. Both zero and one
spike have probability $e^{-1}$; two spikes have probability $e^{-1}/2$. A binary response with the
same mean would not be this model.

Source: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge
University Press, 2014), [§10.2.1, Eqs.
(10.21)–(10.23)](https://neuronaldynamics.epfl.ch/online/Ch10.S2.html), conditional count model and
product likelihood; [§11.3.1, Fig. 11.10](https://neuronaldynamics.epfl.ch/online/Ch11.S3.html),
independent cells in population decoding. -/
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
