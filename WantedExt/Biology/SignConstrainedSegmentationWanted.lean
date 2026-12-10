/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.SignConstrainedSegmentation

/-! # Sign-constrained three-segment breakpoint segmentation -/

@[expose] public section

namespace WantedExt.Biology.SignConstrainedSegmentationWanted

open Finset
open MathlibExt.Probability.Statistics.SignConstrainedSegmentation
open Cslib.Bioinformatics.Rearrangement.SignConstrainedSegmentation

/-- Sign-constrained segmentation of the covered positions between two synteny blocks.
Uncovered positions have been removed; `I k` is `1` for hits only from the first orthologue's
flank, `-1` for hits only from the second, and `0` for hits from both. The first `n` entries
are indexed from zero, and cut `u` follows the first `u` entries.

`loss` fits the positive first-segment mean, zero in the middle, and the negative last-segment
mean. Empty ends cost zero; a nonempty end with an inadmissible sign costs positive infinity.
`firstGain` and `lastGain` are the squared prefix and suffix sums divided by their lengths,
with zero for empty ends and negative infinity for inadmissible nonempty ends.

The loss separates into total squared energy minus the two gains. Every independently
maximizing pair is ordered and globally optimal, including ties and the empty input. The
executable rational scans attain these maxima and read exactly `2 * n` observations, one
forward scan and one backward scan with negation, without enumerating cut pairs. The cost
model charges one tick per indexed input read. Each scan update has a fixed number of scalar
operations; under unit-cost arithmetic, comparisons and indexed access this gives `O(n)`
work instead of the `O(n^2)` pair scan. The read count does not assert a bit-complexity bound.

Source: C. Lemaitre, E. Tannier, C. Gautier and M.-F. Sagot, "Precise detection of rearrangement
breakpoints in mammalian chromosomes", BMC Bioinformatics 9 (2008), 286, Methods,
"Refining the breakpoints", Equation (1), and "Speed-up", Lemma 1,
https://doi.org/10.1186/1471-2105-9-286, PMCID PMC2443379. -/
public theorem_wanted segmentation_by_independent_scans (n : ℕ) (I : ℕ → ℚ)
    (hI : ∀ k < n, I k = -1 ∨ I k = 0 ∨ I k = 1) :
    let x : ℕ → ℝ := fun k => (I k : ℝ)
    (∀ (u₁ u₂ : ℕ) (_hu : u₁ ≤ u₂) (_hn : u₂ ≤ n),
      loss x n u₁ u₂ = ((∑ k ∈ range n, x k ^ 2 : ℝ) : EReal) -
        firstGain x u₁ - lastGain x n u₂) ∧
    (∀ (x₁ x₂ : ℕ) (_h₁n : x₁ ≤ n) (_h₂n : x₂ ≤ n)
        (_h₁ : ∀ u ≤ n, firstGain x u ≤ firstGain x x₁)
        (_h₃ : ∀ u ≤ n, lastGain x n u ≤ lastGain x n x₂),
      x₁ ≤ x₂ ∧ ∀ u₁ u₂, u₁ ≤ u₂ → u₂ ≤ n →
        loss x n x₁ x₂ ≤ loss x n u₁ u₂) ∧
    (let (a, b) := (scanCuts I n).ret;
      a ≤ b ∧ b ≤ n ∧
        (∀ u ≤ n, firstGain x u ≤ firstGain x a) ∧
        (∀ u ≤ n, lastGain x n u ≤ lastGain x n b) ∧
        (∀ u₁ u₂, u₁ ≤ u₂ → u₂ ≤ n → loss x n a b ≤ loss x n u₁ u₂)) ∧
    ((scanCuts I n).ret =
      ((scan I n).ret.cut, n - (scan (fun k => -I (n - 1 - k)) n).ret.cut) ∧
      (scan I n).time = n ∧
      (scan (fun k => -I (n - 1 - k)) n).time = n ∧
      (scanCuts I n).time = 2 * n)

end WantedExt.Biology.SignConstrainedSegmentationWanted
