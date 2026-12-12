/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CopyNumberGainTiming

/-! # Linear-programming bounds on the timing of copy-number gains -/

@[expose] public section

namespace WantedExt.Biology.CopyNumberGainTimingWanted

open Domains.Biology.CancerGenomics.CopyNumberGainTiming

/-- **Copy-number gain timing for singular and mixed-length histories.** For a square history
matrix `G : HistoryMatrix (Fin (K + 1)) K` with `G.toMatrix.det = 0`, the allele-state
distribution `G.stateFreq` is not injective on the time simplex `timeSimplex K`. For a finite
family of history matrices `H h : HistoryMatrix ι (K h)`, where history `h` has `K h` gains,
and an allele-state distribution `q` with some nonempty feasible set `(H h).feasible q`, every
choice of a stage `endpoint h` for each history has an attained maximum over the family: some
history `h` and timing `t` feasible for it give the greatest value of `u (endpoint h')` over all
histories `h'` and timings `u` feasible for `H h'`.

Compare, in `Domains.Biology.CancerGenomics.CopyNumberGainTiming`, `timing_unique` (an invertible
square history matrix identifies the timing), `isGreatest_stageBound` (one history) and
`exists_eq_familyStageBound` with `le_familyStageBound` (histories with the same number of gains, at
one common stage).

Source: Z. Wang et al., "Evolving copy number gains promote tumor expansion and bolster
mutational diversification", Nature Communications 15 (2024) 2025, Methods, "Estimating the
upper bounds of SCNA timing", Eqs. (8)–(9) and the linear program after them,
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). The source does not prove the
attainment of the maxima or the non-injectivity for a general singular square history matrix. -/
public theorem_wanted copyNumberGainTiming_bounds {α ι : Type*} [Fintype α] [Fintype ι] :
    (∀ (K : ℕ) (G : HistoryMatrix (Fin (K + 1)) K),
      G.toMatrix.det = 0 → ¬Set.InjOn G.stateFreq (timeSimplex K)) ∧
    (∀ (K : α → ℕ) (H : (h : α) → HistoryMatrix ι (K h)) (q : ι → ℝ),
      (∃ h, ((H h).feasible q).Nonempty) → ∀ endpoint : (h : α) → Fin (K h + 1),
        ∃ (h : α) (t : Fin (K h + 1) → ℝ), t ∈ (H h).feasible q ∧
          IsGreatest {x : ℝ | ∃ (h' : α) (u : Fin (K h' + 1) → ℝ),
            u ∈ (H h').feasible q ∧ x = u (endpoint h')} (t (endpoint h)))

end WantedExt.Biology.CopyNumberGainTimingWanted
