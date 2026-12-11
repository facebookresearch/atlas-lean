/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace WantedExt.Biology.PairBasedSTDPWanted

open MeasureTheory

/-- The asymmetric exponential STDP window, with zero update for simultaneous spikes. -/
noncomputable def learningWindow (APlus AMinus tauPlus tauMinus s : ℝ) : ℝ :=
  if 0 < s then APlus * Real.exp (-s / tauPlus)
  else if s < 0 then -AMinus * Real.exp (s / tauMinus)
  else 0

/-- The application time of a spike pair, stored with the presynaptic time first and the
postsynaptic time second: the later of the two spike times, `max pair.1 pair.2`. -/
def applicationTime (pair : ℝ × ℝ) : ℝ :=
  max pair.1 pair.2

/-- Apply the first `n` pair increments in list order, clipping after each increment. -/
noncomputable def weightAfter (W : ℝ → ℝ) (wMax initial : ℝ)
    (pairs : List (ℝ × ℝ)) (n : ℕ) : ℝ :=
  (pairs.take n).foldl (fun w pair => min wMax (max 0 (w + W (pair.2 - pair.1)))) initial

/-- The weight at time `t`, including every pair whose later spike has occurred. -/
noncomputable def weightAt (W : ℝ → ℝ) (wMax initial : ℝ)
    (pairs : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  weightAfter W wMax initial
    (pairs.filter (fun pair => decide (applicationTime pair ≤ t))) pairs.length

/-- **All-to-all additive pair-based STDP.** For positive amplitudes, time constants and
weight cap, the exponential learning window is integrable with total integral
`APlus * tauPlus - AMinus * tauMinus`. Every presynaptic/postsynaptic spike pair contributes
`W (tPost - tPre)` at the later spike time. The schedule contains all pairs with multiplicity
and is chronological. Equal-time ties are processed in the supplied schedule's list order;
no independence of that choice is asserted. The raw increments sum over all pairs, while
weights are clipped to `[0, wMax]` after each increment. Spike lists may be empty. The initial
weight is assumed to be in this interval so that the bounds also cover the initial state.

Sources: S. Song, K. D. Miller and L. F. Abbott, "Competitive Hebbian learning through
spike-timing-dependent synaptic plasticity", Nature Neuroscience 3(9) (2000), 919–926,
https://doi.org/10.1038/78829; R. Kempter, W. Gerstner and J. L. van Hemmen, "Hebbian learning
and spiking neurons", Physical Review E 59(4) (1999), 4498–4514, Eq. (1),
https://doi.org/10.1103/PhysRevE.59.4498. -/
public theorem_wanted pair_based_stdp_learning_window
    (APlus AMinus tauPlus tauMinus wMax : ℝ)
    (hAPlus : 0 < APlus) (hAMinus : 0 < AMinus)
    (hTauPlus : 0 < tauPlus) (hTauMinus : 0 < tauMinus) (hWMax : 0 < wMax)
    (pre post : List ℝ) (schedule : List (ℝ × ℝ))
    (hPairs : schedule.Perm (pre.product post))
    (hChronological : schedule.Pairwise (fun p q => applicationTime p ≤ applicationTime q))
    (initial : ℝ) (hInitial : initial ∈ Set.Icc 0 wMax) :
    let W := learningWindow APlus AMinus tauPlus tauMinus
    (∀ s : ℝ, 0 < s → W s = APlus * Real.exp (-s / tauPlus)) ∧
    (∀ s : ℝ, s < 0 → W s = -AMinus * Real.exp (s / tauMinus)) ∧
    W 0 = 0 ∧
    Integrable W ∧
    (∫ s : ℝ, W s) = APlus * tauPlus - AMinus * tauMinus ∧
    (schedule.map (fun pair => W (pair.2 - pair.1))).sum =
      (post.map (fun tPost => (pre.map (fun tPre => W (tPost - tPre))).sum)).sum ∧
    weightAfter W wMax initial schedule 0 = initial ∧
    (∀ i : Fin schedule.length,
      weightAfter W wMax initial schedule (i.val + 1) =
        min wMax (max 0 (weightAfter W wMax initial schedule i.val +
          W ((schedule[i.val]'i.isLt).2 - (schedule[i.val]'i.isLt).1)))) ∧
    (∀ n : ℕ, n ≤ schedule.length →
      weightAfter W wMax initial schedule n ∈ Set.Icc 0 wMax) ∧
    (∀ t : ℝ, weightAt W wMax initial schedule t =
      weightAfter W wMax initial schedule
        (schedule.takeWhile (fun pair => decide (applicationTime pair ≤ t))).length)

end WantedExt.Biology.PairBasedSTDPWanted
