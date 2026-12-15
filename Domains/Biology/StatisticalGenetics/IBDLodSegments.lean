/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.SingleMarkerIBDLod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Reported IBD segments: intervals of summed IBD LOD scores

Browning and Browning's IBDseq sums the single-marker IBD LOD scores of a pair of samples
over intervals of consecutive markers and reports an interval when its sum is above a
specified value and cannot be increased by expanding the interval. This module states that
report predicate on the sequence of marker scores of one chromosome.

## Main definitions

* `Domains.Biology.StatisticalGenetics.IBDLodSegments.markerScores`: the IBD LOD scores of the
  consecutive markers of a pair, from a score `lod` as in
  `WantedExt.Biology.SingleMarkerIBDLodWanted`.
* `Domains.Biology.StatisticalGenetics.IBDLodSegments.intervalScore`: the sum of the scores of an
  interval of consecutive markers, in `WithBot ℝ`.
* `Domains.Biology.StatisticalGenetics.IBDLodSegments.IsReportedInterval`: the interval is
  nonempty (`a ≤ b`), its sum is strictly above a threshold and no expansion of the interval has a
  larger sum.

## Main results

* `Domains.Biology.StatisticalGenetics.IBDLodSegments.intervalScore_eq_bot_iff`: an interval has sum
  `⊥` exactly when it contains a marker with score `⊥`.
* `Domains.Biology.StatisticalGenetics.IBDLodSegments.IsReportedInterval.score_ne_bot`,
  `Domains.Biology.StatisticalGenetics.IBDLodSegments.not_isReportedInterval_of_score_eq_bot`: a
  reported interval has a sum different from `⊥`, so it contains no marker with score `⊥`.
* `Domains.Biology.StatisticalGenetics.IBDLodSegments.isReportedInterval_coe_iff`: for finite scores
  the predicate is the same condition on real sums.

## Implementation notes

The source describes chromosome intervals of variants. They are represented by the indices of
the scored markers of one chromosome in order of position, so an interval is a run `a ≤ i ≤ b`
of consecutive markers. The scores are `WithBot ℝ`-valued like `SingleMarkerIBDLodWanted.Score`:
the value `⊥` (the logarithm of a zero likelihood ratio) stays a value of the sum, and no
finite-score hypothesis is added. Nothing here asserts that a scanning algorithm computes the
reported intervals, its running time, or anything about the thinning of markers for linkage
equilibrium that the source describes alongside.

## References

* [B. L. Browning and S. R. Browning, *Detecting identity by descent and estimating genotype
  error rates in sequence data* (Material and Methods, "IBD LOD Score")][browning2013ibdseq]
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.IBDLodSegments

open WantedExt.Biology.SingleMarkerIBDLodWanted

/-- **IBD LOD scores of consecutive markers.** The score of the `i`-th marker of a pair of
samples is `lod (p i) (error i) (g i) (h i)`, with `p i` the allele law and `error i` the allele
error law of the marker and `g i` and `h i` the allele calls of the two samples. Here `lod` is
any score, and its values, including `⊥`, are used as they are. The source's conventions (the
score `0` for a missing call, and `⊥` for a zero IBD likelihood with a positive non-IBD likelihood)
are those of a score that satisfies `ScoreIdentities`, which
`singleMarkerIBDLod_specification` shows exists.

Source: [B. L. Browning and S. R. Browning, *Detecting identity by descent and estimating genotype
error rates in sequence data* (Material and Methods, "IBD LOD Score")][browning2013ibdseq]. -/
def markerScores (lod : Score) {n : ℕ} (p error : Fin n → PMF Bool)
    (g h : Fin n → AlleleCalls) : Fin n → WithBot ℝ :=
  fun i => lod (p i) (error i) (g i) (h i)

/-- **Sum of the scores over an interval of markers.** For the scores `s` of the markers
`0, …, n - 1` and markers `a` and `b`, the sum `∑_{a ≤ i ≤ b} s i` in `WithBot ℝ`, so that it is
`⊥` exactly when some marker of the interval has score `⊥`. It is `0` when `b < a`.

Source: [B. L. Browning and S. R. Browning, *Detecting identity by descent and estimating genotype
error rates in sequence data* (Material and Methods, "IBD LOD Score")][browning2013ibdseq]. The sum
over the scores in `WithBot ℝ`, with its values for an interval containing `⊥` and for `b < a`, is
introduced here. -/
def intervalScore {n : ℕ} (s : Fin n → WithBot ℝ) (a b : Fin n) : WithBot ℝ :=
  ∑ i ∈ Finset.Icc a b, s i

/-- **Reported interval of marker scores.** For the scores `s` of consecutive markers and a
threshold `τ`, the interval of markers `a ≤ i ≤ b` is reported when

* `a ≤ b`, so that the interval is nonempty,
* its sum `intervalScore s a b` is strictly greater than `τ`, and
* the sum cannot be increased by expanding the interval: every interval `a' ≤ i ≤ b'` with
  `a' ≤ a` and `b ≤ b'` has `intervalScore s a' b' ≤ intervalScore s a b`.

An expansion with the same sum does not stop an interval from being reported: an interval and
a larger interval with the same sum can both be reported, and a reported interval need not be
maximal under inclusion among the intervals with sum above `τ`. The sum of an expansion that
contains a marker with score `⊥` is `⊥`, which is at most every sum, and an interval with sum
`⊥` is never reported. The statement does not claim that a particular scanning algorithm finds the
reported intervals.

Source: [B. L. Browning and S. R. Browning, *Detecting identity by descent and estimating genotype
error rates in sequence data* (Material and Methods, "IBD LOD Score", the paragraph that begins
"For each pair of samples, we find and report all chromosome
intervals")][browning2013ibdseq]. -/
def IsReportedInterval {n : ℕ} (s : Fin n → WithBot ℝ) (τ : ℝ) (a b : Fin n) : Prop :=
  a ≤ b ∧ (τ : WithBot ℝ) < intervalScore s a b ∧
    ∀ a' b' : Fin n, a' ≤ a → b ≤ b' → intervalScore s a' b' ≤ intervalScore s a b

/-- **Sum `⊥` over an interval of markers.** The sum `intervalScore s a b` of the scores of the
markers `a ≤ i ≤ b` is `⊥` exactly when the interval contains a marker with score `⊥`.

Source: derived here. -/
theorem intervalScore_eq_bot_iff {n : ℕ} (s : Fin n → WithBot ℝ) (a b : Fin n) :
    intervalScore s a b = ⊥ ↔ ∃ i ∈ Finset.Icc a b, s i = ⊥ :=
  WithBot.sum_eq_bot_iff

/-- **A reported interval has a sum other than `⊥`.** If the interval of markers `a ≤ i ≤ b` is
reported for the scores `s` at a threshold `τ`, its sum `intervalScore s a b` is not `⊥`.

Source: derived here. -/
theorem IsReportedInterval.score_ne_bot {n : ℕ} {s : Fin n → WithBot ℝ} {τ : ℝ} {a b : Fin n}
    (h : IsReportedInterval s τ a b) : intervalScore s a b ≠ ⊥ :=
  (WithBot.bot_lt_iff_ne_bot.mp ((WithBot.bot_lt_coe τ).trans h.2.1))

/-- **An interval containing a marker with score `⊥` is not reported.** If some marker `i` with
`a ≤ i ≤ b` has score `⊥`, the interval of markers `a ≤ i ≤ b` is not reported at any threshold.

Source: derived here. -/
theorem not_isReportedInterval_of_score_eq_bot {n : ℕ} {s : Fin n → WithBot ℝ} {τ : ℝ}
    {a b i : Fin n} (hi : i ∈ Finset.Icc a b) (hs : s i = ⊥) : ¬ IsReportedInterval s τ a b :=
  fun h => h.score_ne_bot ((intervalScore_eq_bot_iff s a b).mpr ⟨i, hi, hs⟩)

/-- **Reported intervals for finite scores.** If every marker score is a real number `r i`,
the interval of markers `a ≤ i ≤ b` is reported at threshold `τ` exactly when `a ≤ b`, the real
sum `∑_{a ≤ i ≤ b} r i` is strictly greater than `τ`, and no interval `a' ≤ i ≤ b'` with
`a' ≤ a` and `b ≤ b'` has a larger real sum.

Source: [B. L. Browning and S. R. Browning, *Detecting identity by descent and estimating genotype
error rates in sequence data* (Material and Methods, "IBD LOD Score")][browning2013ibdseq]. The
reduction to real sums is derived here. -/
theorem isReportedInterval_coe_iff {n : ℕ} (r : Fin n → ℝ) (τ : ℝ) (a b : Fin n) :
    IsReportedInterval (fun i => (r i : WithBot ℝ)) τ a b ↔
      a ≤ b ∧ τ < ∑ i ∈ Finset.Icc a b, r i ∧
        ∀ a' b' : Fin n, a' ≤ a → b ≤ b' →
          ∑ i ∈ Finset.Icc a' b', r i ≤ ∑ i ∈ Finset.Icc a b, r i := by
  have hsum (a b : Fin n) : intervalScore (fun i => (r i : WithBot ℝ)) a b =
      ((∑ i ∈ Finset.Icc a b, r i : ℝ) : WithBot ℝ) := by
    simp [intervalScore]
  simp only [IsReportedInterval, hsum, WithBot.coe_lt_coe, WithBot.coe_le_coe]

end Domains.Biology.StatisticalGenetics.IBDLodSegments
