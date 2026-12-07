/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Basic

/-! # Peristimulus time histogram -/

@[expose] public section

namespace WantedExt.Biology.PeristimulusTimeHistogramWanted

open scoped BigOperators

open Classical in
/-- Number of spike occurrences in the half-open interval `[a, b)`. Repeated timestamps
in the list contribute separately. -/
noncomputable def spikeCount (spikes : List ℝ) (a b : ℝ) : ℕ :=
  spikes.countP (fun s => decide (s ∈ Set.Ico a b))

/-- **Peristimulus time histogram.** The lists `spikes k` record all spike occurrences
of one neuron in `K` complete repetitions of the same stimulus, aligned at the same
stimulus event. Times and widths are in seconds, and `hK` requires at least one trial.
For every positive width `Δ`, the height of the common bin `[t, t + Δ)` is the total
spike count across trials divided by `K * Δ`, in spikes per second.

For any finite partition of an observation window into positive-width, pairwise
disjoint half-open bins, the sum of height times width equals the mean spike count
per trial in that window. The bins cover exactly the window and may have different
widths, but each bin is shared by all trials. Lists provide finite counts while
preserving every spike occurrence, including multiple spikes in the same bin.
No distributional or Poisson hypothesis is required.

For example, counts `0, 1, 2, 1` in four trials in a `1 / 20`-second bin give height
`20` spikes per second and area `1` spike per trial. The fraction of trials with at
least one spike is instead `3 / 4`.

Source: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics*
(Cambridge University Press, 2014), §7.2.2, Eq. (7.6),
https://neuronaldynamics.epfl.ch/online/Ch7.S2.html. -/
public def_wanted peristimulusTimeHistogram
    (K : ℕ) (hK : 0 < K) (spikes : Fin K → List ℝ) :
    {height : ℝ → ℝ → ℝ //
      (∀ (t Δ : ℝ), 0 < Δ →
        height t Δ =
          (∑ k : Fin K, (spikeCount (spikes k) t (t + Δ) : ℝ)) / ((K : ℝ) * Δ)) ∧
      ∀ (a b : ℝ) (M : ℕ) (left width : Fin M → ℝ)
        (hwidth : ∀ i, 0 < width i)
        (hcover : (⋃ i, Set.Ico (left i) (left i + width i)) = Set.Ico a b)
        (hdisjoint : ∀ i j, i ≠ j →
          Disjoint (Set.Ico (left i) (left i + width i))
            (Set.Ico (left j) (left j + width j))),
        (∑ i : Fin M, height (left i) (width i) * width i) =
          (∑ k : Fin K, (spikeCount (spikes k) a b : ℝ)) / (K : ℝ)}

end WantedExt.Biology.PeristimulusTimeHistogramWanted
