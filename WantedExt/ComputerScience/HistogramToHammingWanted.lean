/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- **Add/remove differential privacy implies replace-one differential privacy.** For a finite
record universe `U` and any number `n` of rows, the histogram of `S : Fin n → U` counts each
record in `List.ofFn S`; decidable equality is used to compute these counts. If a mechanism
with values in probability measures is `(ε, δ)`-differentially private for `histogramAdj`, with
`ε ≥ 0` and `δ : ℝ≥0∞`, its composition with this histogram is
`(2 * ε, (1 + exp ε) * δ)`-differentially private for `hammingAdj`. Histogram adjacency uses
absolute integer count differences; row adjacency allows at most one differing row, including
equal and empty databases. Both privacy bounds quantify over every measurable output event.

Source: T. Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*,
Section 3.6.2 of *Differential Privacy in Artificial Intelligence: From Theory to Practice*
(2025), or arXiv:2210.00597v4, Section 6.2. The exact error budget is the two-step instance of
`DifferentiallyPrivate.group_sum`. -/
public theorem_wanted differentiallyPrivate_histogram_to_hamming {U Ω : Type*}
    [Fintype U] [DecidableEq U] [MeasurableSpace Ω] {n : ℕ}
    {M : (U → ℕ) → Measure Ω} [∀ x, IsProbabilityMeasure (M x)] {ε : ℝ} {δ : ℝ≥0∞}
    (hε : 0 ≤ ε) (h : DifferentiallyPrivate histogramAdj M ε δ) :
    DifferentiallyPrivate hammingAdj (fun S : Fin n → U ↦ M (fun u ↦ (List.ofFn S).count u))
      (2 * ε) ((1 + ENNReal.ofReal (Real.exp ε)) * δ)

end Cslib.Crypto.Privacy
