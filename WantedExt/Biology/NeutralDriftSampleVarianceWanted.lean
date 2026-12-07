/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import MathlibExt.Probability.FiniteProbability

@[expose] public section

namespace WantedExt.Biology.NeutralDriftSampleVarianceWanted

open MathlibExt.Biology.PopulationGenetics.WrightFisherChain
open MathlibExt.Probability.FiniteProbability

/-- Joint mass of the descendant count and the observed count, starting from `i`:
one neutral Wright–Fisher step on `M` gene copies, followed by `n` independent
observations with replacement, with success probability equal to the descendant frequency. -/
noncomputable def jointWeights (M n : ℕ) (i : Fin (M + 1)) :
    Fin (M + 1) × Fin (n + 1) → ℝ :=
  fun jk => (wrightFisher M).prob i jk.1 *
    (ProbabilityTheory.binomial n (bernstein.z jk.1)).real {jk.2.val}

/-- For a diploid population of `N > 0` individuals, fix the initial allele count
`i ∈ {0, …, 2N}` and write `M = 2N` and `p = i/M`. After one neutral Wright–Fisher
generation, observe `n > 0` independent gene copies with replacement. The variance of
the recorded frequency `Y/n` is `p(1-p)[1/M + (1-1/M)/n]` under `jointWeights`.
The initial count is fixed, both boundary counts are included, and `n` may exceed `M`.

Sources: Á. Jónás et al., Genetics 204 (2016), 723–735, “Correction for two-step sampling,”
equation 6, with `S₀ = N` and `R₀ = n`,
https://academic.oup.com/genetics/article/204/2/723/6046869;
Graham Coop, Population and Quantitative Genetics (August 2020), §4.1, equations 4.1–4.2,
and Appendix A.2, equations A.22 and A.26–A.29,
https://www.zoology.ubc.ca/~whitlock/bio434/popgen_notes.pdf. -/
public theorem_wanted variance_sampleFrequency (N n : ℕ) (i : Fin (2 * N + 1))
    (hN : 0 < N) (hn : 0 < n) :
    let M : ℕ := 2 * N
    let p : ℝ := (i.val : ℝ) / (M : ℝ)
    variance (jointWeights M n i) (fun jk => (jk.2.val : ℝ) / (n : ℝ)) =
      p * (1 - p) * (1 / (M : ℝ) + (1 - 1 / (M : ℝ)) / (n : ℝ))

end WantedExt.Biology.NeutralDriftSampleVarianceWanted
