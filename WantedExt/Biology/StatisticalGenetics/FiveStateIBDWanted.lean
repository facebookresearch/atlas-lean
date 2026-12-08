/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted
public import MathlibExt.Probability.MarkovChain.InhomogeneousForwardBackward
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Logic.Relation

/-!
# Five-state IBD inference and segment calling
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.FiveStateIBDWanted

open WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted
open MathlibExt.Probability.InhomogeneousPathSums
open scoped Matrix

/-- **Five-state IBD rate generator.** The matrix on the prerequisite's non-IBD state `none` and
its four phased IBD pairs whose off-diagonal entries are `ibdIn` from `none` into each pair,
`ibdOut` from each pair into `none`, and `ibdSwitch` between distinct pairs, with diagonal
entries `-(4 * ibdIn)` at `none` and `-(ibdOut + 3 * ibdSwitch)` at each pair; rates are in
inverse Morgans. -/
def generator (ibdIn ibdOut ibdSwitch : ℝ) : Matrix State State ℝ :=
  fun s t => if s = t then
    match s with
    | none => -(4 * ibdIn)
    | some _ => -(ibdOut + 3 * ibdSwitch)
  else match s, t with
    | none, _ => ibdIn
    | _, none => ibdOut
    | some _, some _ => ibdSwitch

/-- **Five-state IBD transition matrix.** The matrix exponential
`exp (r • generator ibdIn ibdOut ibdSwitch)`, for a genetic distance `r` in Morgans. -/
noncomputable def transition (ibdIn ibdOut ibdSwitch r : ℝ) : Matrix State State ℝ :=
  NormedSpace.exp (r • generator ibdIn ibdOut ibdSwitch)

/-- The initial weights `μ(s) · E₀(s)`, the initial weight of each state times its emission at the
first marker. -/
def initialWeights (n : ℕ) (μ : State → ℝ) (E : Fin (n + 1) → State → ℝ) : State → ℝ :=
  fun s => μ s * E 0 s

/-- The step weights `A_t(s, s') · E_{t+1}(s')` for `t < n`, the transition times the destination
marker's emission, and `0` for `t ≥ n`. -/
def stepWeights (n : ℕ) (A : Fin n → Matrix State State ℝ)
    (E : Fin (n + 1) → State → ℝ) : ℕ → State → State → ℝ :=
  fun t s s' => if h : t < n then A ⟨t, h⟩ s s' * E (Fin.succ ⟨t, h⟩) s' else 0

/-- The sum, over all hidden paths, of the path weights built from the initial and step weights
(the observation likelihood when the initial weights, transitions and emissions are
probabilities). -/
noncomputable def evidence (n : ℕ) (μ : State → ℝ) (A : Fin n → Matrix State State ℝ)
    (E : Fin (n + 1) → State → ℝ) : ℝ :=
  ∑ x : Fin (n + 1) → State,
    pathWeight (initialWeights n μ E) (stepWeights n A E) n x

/-- The forward–backward ratio `α_l(s) β_l(s) / ∑_t α_l(t) β_l(t)` at marker `l`, where `α` is the
forward vector of the initial and step weights and `β` the backward vector with terminal
weight `1`. -/
noncomputable def posterior (n : ℕ) (μ : State → ℝ) (A : Fin n → Matrix State State ℝ)
    (E : Fin (n + 1) → State → ℝ) (l : Fin (n + 1)) (s : State) : ℝ :=
  let α := forwardVec (initialWeights n μ E) (stepWeights n A E) l.val
  let β := backwardVec (stepWeights n A E) (fun _ => (1 : ℝ)) (n - l.val) l.val
  α s * β s / ∑ t, α t * β t

/-- Inclusive marker endpoints of a segment. -/
abbrev Segment (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- The genetic length `pos(end) - pos(start)` of a segment, in Morgans. -/
def geneticLength (n : ℕ) (pos : Fin (n + 1) → ℝ) (a : Segment n) : ℝ :=
  pos a.2 - pos a.1

/-- Parameters for calling and postprocessing; lengths and gaps are in Morgans and density
is the number of markers per Morgan. No numerical defaults are imposed. -/
structure CallingParameters where
  /-- Call markers with non-IBD posterior strictly below this value. -/
  posteriorThreshold : ℝ
  /-- Retain runs whose endpoint distance strictly exceeds this value. -/
  minimumLength : ℝ
  /-- Both runs must strictly exceed this length to be eligible for merging. -/
  mergeLength : ℝ
  /-- Merge across endpoint distances strictly smaller than this value. -/
  maximumGap : ℝ
  /-- Retain final intervals with at least this many markers per Morgan. -/
  minimumDensity : ℝ

/-- A maximal consecutive run of markers, with inclusive endpoints `start ≤ end`, at which the
sequence `p0` is strictly below `threshold`. -/
def maximalRun (n : ℕ) (p0 : Fin (n + 1) → ℝ) (threshold : ℝ) (a : Segment n) : Prop :=
  a.1 ≤ a.2 ∧
    (∀ l, a.1 ≤ l → l ≤ a.2 → p0 l < threshold) ∧
    (∀ l, l.val + 1 = a.1.val → threshold ≤ p0 l) ∧
    (∀ l, a.2.val + 1 = l.val → threshold ≤ p0 l)

/-- Maximal runs passing the minimum genetic-length cutoff. -/
noncomputable def longRuns (n : ℕ) (pos p0 : Fin (n + 1) → ℝ)
    (c : CallingParameters) : Finset (Segment n) := by
  classical
  exact Finset.univ.filter fun a =>
    maximalRun n p0 c.posteriorThreshold a ∧ c.minimumLength < geneticLength n pos a

/-- An eligible link between consecutive retained runs. Gap length is the distance from the
left run's last marker to the right run's first marker. -/
def mergeNext (n : ℕ) (pos : Fin (n + 1) → ℝ) (c : CallingParameters)
    (runs : Finset (Segment n)) (a b : Segment n) : Prop :=
  a ∈ runs ∧ b ∈ runs ∧ a.2 < b.1 ∧
    (∀ d ∈ runs, ¬ (a.2 < d.1 ∧ d.2 < b.1)) ∧
    c.mergeLength < geneticLength n pos a ∧ c.mergeLength < geneticLength n pos b ∧
    pos b.1 - pos a.2 < c.maximumGap

/-- Hulls of maximal chains of eligible merge links; isolated runs are singleton chains. -/
noncomputable def mergedRuns (n : ℕ) (pos : Fin (n + 1) → ℝ) (c : CallingParameters)
    (runs : Finset (Segment n)) : Finset (Segment n) := by
  classical
  exact Finset.univ.filter fun a => ∃ u ∈ runs, ∃ v ∈ runs,
    a = (u.1, v.2) ∧ Relation.ReflTransGen (mergeNext n pos c runs) u v ∧
      (∀ d ∈ runs, ¬ mergeNext n pos c runs d u) ∧
      (∀ d ∈ runs, ¬ mergeNext n pos c runs v d)

/-- The number of markers in the inclusive interval, including markers in merged gaps, divided
by its genetic length (with the conventions that the count is `1` when `start > end` and the
density is `0` when the genetic length is `0`). -/
noncomputable def markerDensity (n : ℕ) (pos : Fin (n + 1) → ℝ) (a : Segment n) : ℝ :=
  ((a.2.val - a.1.val + 1 : ℕ) : ℝ) / geneticLength n pos a

/-- Call maximal runs, apply the length cutoff, merge, and then filter by marker density. -/
noncomputable def calledSegments (n : ℕ) (pos p0 : Fin (n + 1) → ℝ)
    (c : CallingParameters) : Finset (Segment n) := by
  classical
  exact (mergedRuns n pos c (longRuns n pos p0 c)).filter fun a =>
    c.minimumDensity ≤ markerDensity n pos a

/-- **Five-state IBD hidden Markov model with phase switching.** The nonempty sequence has
`n + 1` biallelic markers at nondecreasing genetic positions in Morgans. The prerequisite's
`State` labels non-IBD by `none` and the four phased pairs by `some (i, j)`, with `true`
selecting haplotype A and `false` selecting B in each individual. Nonnegative entry, exit and
switch rates give the row generator below and stochastic matrix-exponential transitions.
Given generic nonnegative marker-specific emission likelihoods, initial probability weights,
and positive total evidence, forward–backward computes normalized hidden-path marginals,
in particular the non-IBD posterior used for calling.

Postprocessing uses inclusive marker endpoints and strict posterior, minimum-length,
merge-length and gap comparisons. Retained runs are merged along maximal chains of consecutive
eligible runs, with both constituent runs longer than `mergeLength`; density filtering follows
merging and counts every marker inside the resulting hull. These explicit conventions
parameterize the page's qualitative cutoffs; no numerical defaults, cutoff ranges, or relation
between the calling and merging length cutoffs are imposed.

Source: H. Ringbauer, Y. Huang, A. Akbari, S. Mallick, I. Olalde, N. Patterson and D. Reich,
"Accurate detection of identity-by-descent segments in human ancient DNA", Nature Genetics 56
(2024), Methods, "The HMM", "Transition probabilities", Equation 1, and
"Postprocessing: calling IBD segments", DOI: 10.1038/s41588-023-01582-w,
PMCID: PMC10786714. -/
public theorem_wanted fiveStateIBD_forwardBackward_calling
    (n : ℕ) (pos : Fin (n + 1) → ℝ) (hpos : Monotone pos)
    (ibdIn ibdOut ibdSwitch : ℝ) (hin : 0 ≤ ibdIn) (hout : 0 ≤ ibdOut)
    (hswitch : 0 ≤ ibdSwitch)
    (μ : State → ℝ) (hμ0 : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1)
    (E : Fin (n + 1) → State → ℝ) (hE : ∀ l s, 0 ≤ E l s)
    (c : CallingParameters) :
    let Q := generator ibdIn ibdOut ibdSwitch
    let A := fun l : Fin n =>
      transition ibdIn ibdOut ibdSwitch (pos l.succ - pos l.castSucc)
    (∀ j : Bool × Bool, Q none (some j) = ibdIn ∧ Q (some j) none = ibdOut) ∧
    (∀ j k : Bool × Bool, j ≠ k → Q (some j) (some k) = ibdSwitch) ∧
    (∀ s, Q s s = -∑ t : State, if t = s then 0 else Q s t) ∧
    (∀ s, ∑ t, Q s t = 0) ∧
    (∀ l : Fin n, 0 ≤ pos l.succ - pos l.castSucc ∧
      A l = NormedSpace.exp ((pos l.succ - pos l.castSucc) • Q) ∧
      (∀ s t, 0 ≤ A l s t) ∧ (∀ s, ∑ t, A l s t = 1)) ∧
    (0 < evidence n μ A E →
      (∀ l : Fin (n + 1),
        evidence n μ A E = ∑ s,
          forwardVec (initialWeights n μ E) (stepWeights n A E) l.val s *
            backwardVec (stepWeights n A E) (fun _ => (1 : ℝ)) (n - l.val) l.val s) ∧
      (∀ l s, posterior n μ A E l s =
        (∑ z : Fin (n + 1) → State, if z l = s then
          pathWeight (initialWeights n μ E) (stepWeights n A E) n z else 0) /
            evidence n μ A E) ∧
      (∀ l s, posterior n μ A E l s ∈ Set.Icc 0 1) ∧
      (∀ l, ∑ s, posterior n μ A E l s = 1) ∧
      let p0 := fun l => posterior n μ A E l none
      let runs := longRuns n pos p0 c
      (∀ a, a ∈ runs ↔ maximalRun n p0 c.posteriorThreshold a ∧
        c.minimumLength < geneticLength n pos a) ∧
      (∀ a, a ∈ calledSegments n pos p0 c ↔
        (∃ u ∈ runs, ∃ v ∈ runs,
          a = (u.1, v.2) ∧ Relation.ReflTransGen (mergeNext n pos c runs) u v ∧
            (∀ d ∈ runs, ¬ mergeNext n pos c runs d u) ∧
            (∀ d ∈ runs, ¬ mergeNext n pos c runs v d)) ∧
        c.minimumDensity ≤ markerDensity n pos a))

end WantedExt.Biology.StatisticalGenetics.FiveStateIBDWanted
