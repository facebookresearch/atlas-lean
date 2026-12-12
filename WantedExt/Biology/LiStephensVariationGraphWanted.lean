/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.LiStephensVariationGraph
public import Cslib.Algorithms.Lean.TimeM

/-!
# Li–Stephens recombination likelihood on variation graphs

The proved variation-graph Li–Stephens API supplies the mosaic likelihood, left-maximal match
classes, their two-sum recurrence, a semantic graph positional Burrows–Wheeler interval interface,
and the local mutation law. This module states the missing result for the actual cached forward
algorithm. Each row retains one cursor per active start. The next row extends those cursors once,
introduces one singleton cursor, obtains class sizes from adjacent cumulative interval widths, and
evaluates all nonzero classes from the two shared sums.

`TimeM.time` counts the source's unit-cost events: singleton interval queries, cached right
extensions, visits contributing to the two shared sums, and output-row evaluations. It is not Lean
evaluation time or a RAM-runtime certificate. Unlike an arbitrary trusted annotation, the count is
accumulated by the recursive named algorithm below, with an explicit charge at initialization and
at each transition.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.LiStephensVariationGraphWanted

open Cslib.Algorithms.Lean (TimeM)
open Domains.Biology.PopulationGenetics.LiStephensVariationGraph
open Domains.Biology.PopulationGenetics.VariationGraphLiStephens
open Finset MathlibExt.Probability.InhomogeneousPathSums

variable {V ι I F : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The multiplicity represented by a half-open gPBWT interval. -/
def intervalWidth {H : ι → List V} (idx : IntervalIndex H I) (c : I) : ℕ :=
  (idx.bounds c).2 - (idx.bounds c).1

/-- One active class in a cached indexed row. There are deliberately no correctness fields: the
cursor, class size, and weight invariants are conclusions of the wanted theorem. -/
structure IndexedEntry (I F : Type*) where
  /-- Start node of the left-maximal class. -/
  start : ℕ
  /-- Cached gPBWT cursor for that start. -/
  cursor : I
  /-- Multiplicity of the class. -/
  classSize : ℕ
  /-- Li–Stephens recurrence weight of the class. -/
  weight : F

/-- One row of the cached indexed algorithm, in increasing order of class start. -/
structure IndexedState (I F : Type*) where
  /-- Nonempty left-maximal classes retained by the row. -/
  entries : List (IndexedEntry I F)
  /-- Sum of `classSize * weight` over the retained entries. -/
  total : F

/-- The active starts retained by an indexed state. -/
def IndexedState.activeStarts (state : IndexedState I F) : Finset ℕ :=
  (state.entries.map fun e => e.start).toFinset

/-- The first indexed row. It performs the singleton query for `h 0`, retains start zero exactly
when that interval is nonempty, and applies the source's within-node initial condition. -/
def initialIndexedState [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) : IndexedState I F :=
  let cursor := idx.single (h 0)
  let classSize := intervalWidth idx cursor
  let weight := (1 - ρ + (classSize : F) * ρ) ^ (len (h 0) - 1)
  let entries : List (IndexedEntry I F) :=
    if 0 < classSize then [{ start := 0, cursor, classSize, weight }] else []
  { entries
    total := (entries.map fun entry => (entry.classSize : F) * entry.weight).sum }

/-- An extended old cursor or the singleton cursor for the newly starting class. Old values are
carried so the two shared sums require no table lookup. -/
structure Candidate (I F : Type*) where
  /-- Candidate class start. -/
  start : ℕ
  /-- Extended or singleton gPBWT cursor. -/
  cursor : I
  /-- Class size in the preceding row, or zero for the new start. -/
  oldClassSize : ℕ
  /-- Class weight in the preceding row, absent for the new start. -/
  oldWeight : Option F

/-- A candidate annotated with the class size obtained from adjacent cumulative widths. -/
structure SizedCandidate (I F : Type*) extends Candidate I F where
  /-- Candidate class size in the new row. -/
  classSize : ℕ

/-- Candidates for row `b + 1`: one right extension of each retained cursor, followed by the
singleton cursor for the newly starting class. The list order is inherited from the cached row. -/
def extendCandidates {H : ι → List V} (h : ℕ → V) (idx : IntervalIndex H I)
    (b : ℕ) (state : IndexedState I F) : List (Candidate I F) :=
  state.entries.map (fun entry =>
    { start := entry.start
      cursor := idx.extend entry.cursor (h (b + 1))
      oldClassSize := entry.classSize
      oldWeight := some entry.weight }) ++
    [{ start := b + 1
       cursor := idx.single (h (b + 1))
       oldClassSize := 0
       oldWeight := none }]

/-- Convert cumulative interval widths to consecutive class sizes in one left-to-right pass. -/
def sizeCandidates {H : ι → List V} (idx : IntervalIndex H I) :
    ℕ → List (Candidate I F) → List (SizedCandidate I F)
  | _, [] => []
  | previousWidth, candidate :: candidates =>
      let width := intervalWidth idx candidate.cursor
      { toCandidate := candidate, classSize := width - previousWidth } ::
        sizeCandidates idx width candidates

/-- Contribution of an old class to the continuing-occurrence sum. -/
def oldContribution [CommRing F] (candidate : SizedCandidate I F) : F :=
  match candidate.oldWeight with
  | none => 0
  | some weight => (candidate.classSize : F) * weight

/-- Contribution of an old class to the disappearing-occurrence sum. -/
def lostContribution [CommRing F] (candidate : SizedCandidate I F) : F :=
  match candidate.oldWeight with
  | none => 0
  | some weight =>
      ((candidate.oldClassSize : F) - candidate.classSize) * weight

/-- The new recurrence weight of one sized candidate. -/
def nextWeight [CommRing F] (ρ : F) (w n : ℕ)
    (A B : F) (candidate : SizedCandidate I F) : F :=
  let fs := (1 - ρ + (w : F) * ρ) ^ n
  let prior := match candidate.oldWeight with
    | none => 0
    | some weight => (1 - ρ) ^ n * weight
  ρ * fs * (A + B) + (1 - ρ) * (prior + switchCoeff ρ w n * A)

/-- One cached Li–Stephens row transition. Old cursors are extended once, the new cursor is a
singleton query, adjacent cumulative widths give the class sizes, zero-sized candidates are
discarded, and the source's `A` and `B` sums determine every retained output weight.
`switchCoeff` keeps the formula meaningful when the singleton interval is empty. -/
def nextIndexedState [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) (b : ℕ)
    (state : IndexedState I F) : IndexedState I F :=
  let candidates := sizeCandidates idx 0 (extendCandidates h idx b state)
  let A := (candidates.map oldContribution).sum
  let B := (candidates.map lostContribution).sum
  let w := intervalWidth idx (idx.single (h (b + 1)))
  let n := len (h (b + 1)) - 1
  let entries := candidates.filterMap fun candidate =>
    if 0 < candidate.classSize then
      some
        { start := candidate.start
          cursor := candidate.cursor
          classSize := candidate.classSize
          weight := nextWeight ρ w n A B candidate }
    else none
  { entries
    total := (entries.map fun entry => (entry.classSize : F) * entry.weight).sum }

/-- The cached indexed state after row `b`. -/
def runIndexedState [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) : ℕ → IndexedState I F
  | 0 => initialIndexedState H h len idx ρ
  | b + 1 => nextIndexedState H h len idx ρ b (runIndexedState H h len idx ρ b)

/-- The cached algorithm instrumented by its source-level event count. Initialization charges one
singleton query and one evaluation per active output. A transition charges one extension and two
shared-sum visits per old entry, one singleton query, and one evaluation per new entry. -/
def runIndexedTimeM [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) : ℕ → TimeM ℕ (IndexedState I F)
  | 0 =>
      let state := initialIndexedState H h len idx ρ
      { ret := state, time := state.entries.length + 1 }
  | b + 1 =>
      let previous := runIndexedTimeM H h len idx ρ b
      let next := nextIndexedState H h len idx ρ b previous.ret
      { ret := next
        time := previous.time + 3 * previous.ret.entries.length + 1 + next.entries.length }

omit [DecidableEq ι] in
/-- Instrumentation preserves the exact cached state returned by the pure recursion. -/
@[simp]
theorem runIndexedTimeM_ret [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) (b : ℕ) :
    (runIndexedTimeM H h len idx ρ b).ret = runIndexedState H h len idx ρ b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [runIndexedTimeM, runIndexedState, ih]

/-- The exact event count accumulated through row `b`. -/
def indexedWork [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) : ℕ → ℕ
  | 0 => (runIndexedState H h len idx ρ 0).entries.length + 1
  | b + 1 => indexedWork H h len idx ρ b +
      3 * (runIndexedState H h len idx ρ b).entries.length + 1 +
        (runIndexedState H h len idx ρ (b + 1)).entries.length

omit [DecidableEq ι] in
/-- `indexedWork` is exactly the event count stored in the timed execution. -/
@[simp]
theorem runIndexedTimeM_time [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) (b : ℕ) :
    (runIndexedTimeM H h len idx ρ b).time = indexedWork H h len idx ρ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      simp only [runIndexedTimeM, indexedWork]
      rw [ih, runIndexedTimeM_ret]
      rfl

/-- The maximum active-row width through row `b`. -/
def maxIndexedActive [CommRing F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (ρ : F) (b : ℕ) : ℕ :=
  (range (b + 1)).sup fun j => (runIndexedState H h len idx ρ j).entries.length

/-- The named indexed likelihood computation. Its return value is the final cached row total scaled
by `πc` once per base pair, and its time is inherited from `runIndexedTimeM`. -/
def indexedLikelihoodTimeM [Field F] (H : ι → List V) (h : ℕ → V) (len : V → ℕ)
    (idx : IntervalIndex H I) (πr : F) (b : ℕ) : TimeM ℕ F :=
  let πc := stayProb (Fintype.card ι) πr
  let ρ := πr / πc
  let timedState := runIndexedTimeM H h len idx ρ b
  let bases := ∑ j ∈ range (b + 1), len (h j)
  { ret := πc ^ bases * timedState.ret.total
    time := timedState.time }

/-- Through node `b`, no member of the reference cohort visits any queried oriented node twice.
This is the explicit sufficient condition under which the article's bound `m ≤ |H|` is valid;
without it, active classes are bounded by reference occurrences rather than cohort members. -/
def SingleVisitThrough (H : ι → List V) (h : ℕ → V) (b : ℕ) : Prop :=
  ∀ j ≤ b, Set.InjOn Prod.fst (↑(positionsOn H (h j)) : Set (Pos H))

open scoped Classical in
/-- Section 2.5's mutation marginal for a normalized ancestral-path law, including the restriction
to nonoverlapping short substitutions, indels, and cycle alternatives encoded by `LocalEdits`. -/
def HasShortMutationMarginal (G : VariationGraph V) (p : G.Path) : Prop :=
  ∀ (r : PMF G.Path) (μ : G.Path → PMF G.Path) (k : ℕ)
      (sites : Set (G.Path × G.Path)),
    (∀ q, ¬ G.LocalEdits k sites q.val p.val → μ q p = 0) →
      r.bind μ p = ∑' q, μ q p * r q ∧
        r.bind μ p = ∑' q,
          if G.LocalEdits k sites q.val p.val then μ q p * r q else 0

/-- **Li–Stephens recombination likelihood on variation graphs.**

For a nonempty observed variation-graph prefix, a finite reference cohort, a semantic gPBWT
interval index, and a recombination weight `πr` with nonzero continuation weight, every cached row
has exactly the true left-maximal active starts, class sizes, class weights, and search intervals.
Consequently the named indexed computation returns the full mosaic likelihood with the source's
initial condition, node-length factors, two shared sums, and final `πc` scaling.

If `m` is the largest active-set size through the prefix, the explicit number of singleton queries,
cached extensions, shared-sum visits, and row evaluations is at most
`(b + 1) * (4 * m + 1)`. Unconditionally, `m` is bounded by the largest number of reference
occurrences of a queried node. Under `SingleVisitThrough`, it is also at most the cohort size. This
retains the source's `O(n · m)` result while making explicit the extra single-visit condition needed
for its claimed `m ≤ |H|` bound when graph paths may revisit an oriented node. The accompanying
mutation clause is Eq. (9) for every normalized recombination prior and every short local mutation
law.

`TimeM.time` is exactly the stated unit-cost index/event model, not a certificate about Lean
execution or a word-RAM implementation. No correctness, likelihood, or complexity conclusion is
an input field.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", *Bioinformatics* 33 (2017), i118–i123,
https://doi.org/10.1093/bioinformatics/btx236, Sections 2.2–2.5, Eqs. (1)–(9), Definitions 1–5,
Claims 1–2, and Corollary 1. -/
public theorem_wanted liStephens_recombination_likelihood_on_variation_graphs
    (G : VariationGraph V) (C : ι → G.Path) (p : G.Path)
    (b : Fin p.val.length)
    (idx : IntervalIndex (fun i => (C i).val) I)
    (πr : ℝ) (hπc : stayProb (Fintype.card ι) πr ≠ 0) :
    let H := fun i => (C i).val
    let h := fun j : ℕ => p.val[j]?.getD p.val[b.val]
    let len := fun v : V × Bool => (G.label v.1).length
    let πc := stayProb (Fintype.card ι) πr
    let ρ := πr / πc
    let run := indexedLikelihoodTimeM H h len idx πr b.val
    let state := runIndexedState H h len idx ρ b.val
    let m := maxIndexedActive H h len idx ρ b.val
    (∀ j ≤ b.val,
      let statej := runIndexedState H h len idx ρ j
      statej.activeStarts = activeClasses H h j ∧
      (∀ entry ∈ statej.entries,
        idx.entries entry.cursor =
          idx.entries (searchInterval H h idx entry.start (j - entry.start)) ∧
        entry.classSize = (classSet H h entry.start j).card ∧
        entry.weight = classWeight H h len ρ j entry.start)) ∧
    state.total = ∑ a ∈ activeClasses H h b.val,
      ((classSet H h a b.val).card : ℝ) * classWeight H h len ρ b.val a ∧
    run.ret = graphLikelihood G C p b πr ∧
    run.time ≤ (b.val + 1) * (4 * m + 1) ∧
    m ≤ (range (b.val + 1)).sup (fun j => (positionsOn H (h j)).card) ∧
    (SingleVisitThrough H h b.val → m ≤ Fintype.card ι) ∧
    HasShortMutationMarginal G p

end WantedExt.Biology.LiStephensVariationGraphWanted
