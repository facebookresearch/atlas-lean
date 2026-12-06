/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.TakeDrop
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.FragmentSeedingSensitivityWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Indices of full partition fragments inside the half-open substring `[start, start + L)`.
A final query remainder shorter than `h` is not a partition fragment. -/
def containedFragments (queryLength start L h : ℕ) : Finset ℕ :=
  (Finset.range (queryLength / h)).filter fun k =>
    start ≤ k * h ∧ (k + 1) * h ≤ start + L

/-- Natural-number division gives the floor in the sensitivity bound when `h > 0`. -/
def minimumSeedCount (L h : ℕ) : ℕ := (L - h + 1) / h

/-- Substitutions and single-base indels count as one error each; a matched column counts zero.
The wanted statement excludes columns with two gaps. -/
def alignmentErrorCount (α : Type*) [DecidableEq α]
    (columns : List (Option α × Option α)) : ℕ :=
  columns.countP fun c => decide (c.1 ≠ c.2)

/-- A fragment's reported reference interval is half-open; identity is a fraction. -/
structure FragmentHit where
  referenceStart : ℕ
  referenceEnd : ℕ
  identityEstimate : ℝ

/-- Half-open boundaries of a merged query/reference segment and its estimated score. -/
structure MergedSegment where
  queryStart : ℕ
  queryEnd : ℕ
  referenceStart : ℕ
  referenceEnd : ℕ
  score : ℝ

/-- Merge a nonempty run of consecutive fragment hits precisely when reference starts are
nondecreasing and adjacent start gaps are at most `l₀`. -/
noncomputable def mergeHits (l₀ first count : ℕ) (hit : ℕ → FragmentHit) :
    Option MergedSegment := by
  classical
  exact if 0 < count ∧ ∀ k ∈ Finset.range (count - 1),
      (hit (first + k)).referenceStart ≤ (hit (first + k + 1)).referenceStart ∧
      (hit (first + k + 1)).referenceStart - (hit (first + k)).referenceStart ≤ l₀ then
    some {
      queryStart := first * (l₀ / 2)
      queryEnd := (first + count) * (l₀ / 2)
      referenceStart := (hit first).referenceStart
      referenceEnd := (hit (first + count - 1)).referenceEnd
      score := ((∑ k ∈ Finset.range count, (hit (first + k)).identityEstimate) /
        (count : ℝ)) * (count * (l₀ / 2) : ℕ)
    }
  else none

/-- Fragment-seeding sensitivity for long local alignments. Query and reference sequences are
finite lists, indexed from zero with half-open substring intervals. The minimum length `l₀`
is positive and even: positivity makes the source's fragment length and partition meaningful.
`columns` gives an end-to-end alignment of the chosen substrings by its two gap-filtered rows;
substitutions and indels divided by query-substring length give its per-base error rate.

With `h = l₀ / 2`, the actual number `N` of fully contained partition fragments is at least
`m = floor((L - h + 1) / h) ≥ 1`. Each fragment inherits an end-to-end subalignment, without
asserting an error-rate bound on that fragment. For mutually independent measurable events
reporting each fragment at its correct target, of common probability `p ∈ [0,1]`, the chance of
at least one correct seed is `1 - (1 - p)^N ≥ 1 - (1 - p)^m`, with attainment when `N = m`.
The boundary-aligned length-four example has `h = 2`, `N = 2`, `m = 1`; at `p = 1/2` its
success probability is `3/4`, exceeding `1/2`. Eligible consecutive hits merge using the first
and last hit boundaries and mean identity estimate times total fragment length.

Here `p` is the correct-target reporting probability of the end-to-end MinHash mapper at
fragment length `h` and threshold `εmax`. The source motivates this parameter using independent
Poisson error counts and independent k-mers to relate Jaccard similarity to expected alignment
error. The sensitivity assertion is conditional on reporting-event independence and `p`;
it does not derive these assumptions from a bound on the realized substring error rate.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru,
"A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018),
Sections 2.1 and 2.1.1 and Figure 2, https://doi.org/10.1093/bioinformatics/bty597. -/
public theorem_wanted fragmentSeeding_sensitivity (α : Type*) [DecidableEq α]
    (Q R : List α) (l₀ start L referenceStart referenceLength : ℕ)
    (εmax : ℝ) (columns : List (Option α × Option α))
    (hl₀ : 0 < l₀) (heven : Even l₀) (hL : l₀ ≤ L)
    (hQsub : start + L ≤ Q.length)
    (hRsub : referenceStart + referenceLength ≤ R.length)
    (hcolumns : ∀ c ∈ columns, c ≠ (none, none))
    (hquery : columns.filterMap Prod.fst = (Q.drop start).take L)
    (hreference : columns.filterMap Prod.snd =
      (R.drop referenceStart).take referenceLength)
    (hεmax : 0 ≤ εmax)
    (herror : (alignmentErrorCount α columns : ℝ) / (L : ℝ) ≤ εmax) :
    let h := l₀ / 2
    let fragments := containedFragments Q.length start L h
    let N := fragments.card
    let m := minimumSeedCount L h
    (m ≤ N ∧ 1 ≤ m) ∧
    (∀ k ∈ fragments, ∃ before middle after : List (Option α × Option α),
      columns = before ++ middle ++ after ∧
      (before.filterMap Prod.fst).length = k * h - start ∧
      middle.filterMap Prod.fst = (Q.drop (k * h)).take h ∧
      middle.filterMap Prod.snd =
        (R.drop (referenceStart + (before.filterMap Prod.snd).length)).take
          (middle.filterMap Prod.snd).length ∧
      (∀ c ∈ middle, c ≠ (none, none))) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (p : ℝ) (events : ↥fragments → Set Ω),
      0 ≤ p → p ≤ 1 →
      (∀ k, MeasurableSet (events k)) → iIndepSet events μ →
      (∀ k, μ.real (events k) = p) →
      μ.real (⋃ k, events k) = 1 - (1 - p) ^ N ∧
      1 - (1 - p) ^ m ≤ μ.real (⋃ k, events k) ∧
      (N = m → μ.real (⋃ k, events k) = 1 - (1 - p) ^ m)) ∧
    ((containedFragments 4 0 4 2).card = 2 ∧ minimumSeedCount 4 2 = 1 ∧
      1 - (1 - (1 / 2 : ℝ)) ^ (containedFragments 4 0 4 2).card = 3 / 4 ∧
      1 - (1 - (1 / 2 : ℝ)) ^ minimumSeedCount 4 2 = 1 / 2 ∧
      1 - (1 - (1 / 2 : ℝ)) ^ (containedFragments 4 0 4 2).card ≠
        1 - (1 - (1 / 2 : ℝ)) ^ minimumSeedCount 4 2) ∧
    (∀ (first count : ℕ) (hit : ℕ → FragmentHit), 0 < count →
      (∀ k ∈ Finset.range (count - 1),
        (hit (first + k)).referenceStart ≤ (hit (first + k + 1)).referenceStart ∧
        (hit (first + k + 1)).referenceStart - (hit (first + k)).referenceStart ≤ l₀) →
      mergeHits l₀ first count hit = some {
        queryStart := first * h
        queryEnd := (first + count) * h
        referenceStart := (hit first).referenceStart
        referenceEnd := (hit (first + count - 1)).referenceEnd
        score := ((∑ k ∈ Finset.range count, (hit (first + k)).identityEstimate) /
          (count : ℝ)) * (count * h : ℕ)
      })

end WantedExt.Biology.FragmentSeedingSensitivityWanted
