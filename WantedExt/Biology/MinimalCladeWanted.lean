/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.MinimalClade

@[expose] public section

open MeasureTheory
open Domains.Biology.PopulationGenetics.Coalescent.MinimalClade
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

namespace WantedExt.Biology.MinimalCladeWanted

/-- **Minimal clade size is a uniform Chinese restaurant table** (Freund–Siri-Jégousse).
For the Bolthausen–Sznitman coalescent (`Λ = volume` on `unitInterval`), let `X_n` be
`minimalCladeSize I ω`, with the individual `I` uniform and independent of the driving steps
under `individualMeasure volume n`. For `n ≥ 2`, almost surely `2 ≤ X_n ≤ n`, and `X_n - 1`
has the law of the size of an occupied table selected uniformly after running the Chinese
restaurant process with parameter `1` on `n - 1` customers. Moreover, `log X_n / log n`
converges in distribution to the uniform law on `[0, 1]`.

The existing definition reads the first merger involving `I` from the first `n` states of
the jump chain. Its identification with the continuous-time external-branch hitting-time
definition is not proved in the imported module. The limit is indexed by sample size
`n + 1` to keep every sample nonempty; this shift does not change the asymptotic claim.

Source: F. Freund and A. Siri-Jégousse, *Minimal clade size in the Bolthausen–Sznitman
coalescent*, Journal of Applied Probability 51 (2014), 657–668,
https://doi.org/10.1239/jap/1409932665, Theorem 1; preprint arXiv:1301.2908v2, Theorem 2.2,
https://doi.org/10.48550/arXiv.1301.2908. -/
theorem_wanted minimalClade_bolthausenSznitman :
    (∀ (n : ℕ) [NeZero n], 2 ≤ n →
      (∀ᵐ p ∂individualMeasure volume n, minimalCladeSize p.1 p.2 ∈ Set.Icc 2 n) ∧
      (individualMeasure volume n).map (fun p ↦ minimalCladeSize p.1 p.2 - 1) =
        (uniformTableSize 1 one_pos (n - 1)).toMeasure) ∧
    TendstoInDistribution
      (fun (n : ℕ) (p : Fin (n + 1) × (ℕ → (SamplePartition (n + 1) →
          SamplePartition (n + 1)) × ℝ)) ↦
        Real.log (minimalCladeSize p.1 p.2) / Real.log ((n + 1 : ℕ) : ℝ))
      Filter.atTop (fun u : unitInterval ↦ (u : ℝ)) (fun n ↦ individualMeasure volume (n + 1))
      volume

end WantedExt.Biology.MinimalCladeWanted
