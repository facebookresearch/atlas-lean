/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

/-! # Fractional-depth pileup polishing with deletion observations -/

@[expose] public section

namespace WantedExt.Biology.FractionalDepthPileupPolishingWanted

inductive Base where
  | a | c | g | t
  deriving DecidableEq

/-- An empty deletion observation, a single base, or an insertion string. -/
abbrev Token := List Base

/-- Aligned read bases in assembly orientation, with the half-open read-coordinate span
attributed to each assembly position. Unaligned clipping is excluded from `bases`.
`none` means no coverage; equal span endpoints represent a covering deletion. -/
structure Alignment where
  bases : List Base
  spanAt : ℕ → Option (ℕ × ℕ)

/-- The initial run of identical bases and one additional base. -/
def endTrim (bases : List Base) : ℕ :=
  match bases with
  | [] => 0
  | b :: _ => (bases.takeWhile (· == b)).length + 1

/-- Retain an observation when its entire span survives trimming both ends.
Equal endpoints yield `some []`, a deletion; insertion tokens contain all bases in the span. -/
def trimmedToken (alignment : Alignment) (x : ℕ) : Option Token :=
  match alignment.spanAt x with
  | none => none
  | some (first, last) =>
      if endTrim alignment.bases ≤ first ∧ first ≤ last ∧
          last + endTrim alignment.bases.reverse ≤ alignment.bases.length then
        some ((alignment.bases.drop first).take (last - first))
      else none

/-- Each inner list is the complete reported alignment collection of one read.
Lists retain alignment multiplicity even when observed tokens coincide. -/
def pileup (reads : List (List Alignment)) (x : ℕ) : List Token :=
  reads.flatMap fun alignments => alignments.filterMap (trimmedToken · x)

def count (reads : List (List Alignment)) (x : ℕ) (ν : Token) : ℕ :=
  (pileup reads x).count ν

/-- One alignment's depth contribution, with `alignmentCount` the read's full reported
alignment count. A surviving deletion contributes the same weight as a base or insertion. -/
noncomputable def depthContribution (alignmentCount : ℕ) (alignment : Alignment)
    (x : ℕ) : ℝ :=
  if (trimmedToken alignment x).isSome then (1 : ℝ) / alignmentCount else 0

/-- Every surviving covering alignment has weight `1 / alignments.length`, using all
reported alignments of its read, including those not covering `x`. Depth and counts use
the same trimmed coverage convention, including empty deletion observations. -/
noncomputable def fractionalDepth (reads : List (List Alignment)) (x : ℕ) : ℝ :=
  (reads.map fun alignments =>
    (alignments.map fun alignment => depthContribution alignments.length alignment x).sum).sum

/-- The default valid fraction, invalid fraction and minimum alignment count. -/
noncomputable def defaultParameters : ℝ × ℝ × ℕ := (1 / 2, 1 / 5, 5)

def Valid (reads : List (List Alignment)) (x : ℕ) (φVal : ℝ) (nMin : ℕ)
    (ν : Token) : Prop :=
  max (φVal * fractionalDepth reads x) (nMin : ℝ) < count reads x ν

def Invalid (reads : List (List Alignment)) (x : ℕ) (φInv : ℝ) (ν : Token) : Prop :=
  (count reads x ν : ℝ) < φInv * fractionalDepth reads x

def CanReplace (reads : List (List Alignment)) (x : ℕ) (φInv φVal : ℝ)
    (nMin : ℕ) (current ν : Token) : Prop :=
  Valid reads x φVal nMin ν ∧
    (∀ μ, Valid reads x φVal nMin μ → μ = ν) ∧
    ν ≠ current ∧
    (∀ μ ∈ pileup reads x, μ ≠ ν → Invalid reads x φInv μ)

noncomputable def polishedCall (reads : List (List Alignment)) (x : ℕ)
    (φInv φVal : ℝ) (nMin : ℕ) (current : Token) : Token := by
  classical
  exact if h : ∃ ν, CanReplace reads x φInv φVal nMin current ν then h.choose else current

/-- Every read with a surviving observation at `x` has exactly one reported alignment. -/
def UniquelyAlignedAt (reads : List (List Alignment)) (x : ℕ) : Prop :=
  ∀ alignments ∈ reads,
    (∃ alignment ∈ alignments, (trimmedToken alignment x).isSome = true) →
      alignments.length = 1

/-- Polypolish's fractional-depth pileup rule for a finite collection of aligned short reads,
with every alignment reported and each read's alignment collection nonempty. Trim the terminal
homopolymer run plus one base at each end. Each surviving alignment supplies an empty deletion
observation, one base, or an insertion string; its count is unweighted and its depth contribution
is the reciprocal of its read's full reported alignment count. Counts and depth use the same
surviving coverage, including deletions, which can be valid replacement calls.

For `0 < φInv < φVal` and `nMin ≥ 1`, a token is valid strictly above
`max (φVal * depth) nMin`, and invalid strictly below `φInv * depth`. Replace the current call
exactly when the replacement is the unique valid token, differs from the current call, and all
other tokens present in the pileup are invalid. Otherwise retain the current call.
The default parameters are `(φVal, φInv, nMin) = (1/2, 1/5, 5)`.

With unique alignment, total counts equal fractional depth; if `φVal ≥ 1/2`, validity is unique.
A present token between the thresholds, including equality, is neither valid nor invalid and
blocks an edit. Select one surviving covered position for each reported alignment of a read:
the `depthContribution` terms used by `fractionalDepth` sum to one over those placements.
This coverage hypothesis excludes trimmed-away sites; the sum takes one contribution per
alignment, not all covered bases or the aggregated depths of possibly overlapping sites.
The source's repeat-depth comparison is approximate; full alignment counts at each repeat copy
remain unweighted.

Source: R. R. Wick and K. E. Holt, "Polypolish: short-read polishing of long-read bacterial genome
assemblies", PLoS Computational Biology (2022), e1009802, Results, "Implementation",
https://doi.org/10.1371/journal.pcbi.1009802. -/
public theorem_wanted polishedCall_iff (reads : List (List Alignment)) (x : ℕ)
    (φInv φVal : ℝ) (nMin : ℕ) (current : Token)
    (hReported : ∀ alignments ∈ reads, 1 ≤ alignments.length)
    (hInv : 0 < φInv) (hFractions : φInv < φVal) (hMin : 1 ≤ nMin) :
    (∀ ν, (polishedCall reads x φInv φVal nMin current = ν ∧ ν ≠ current ↔
      CanReplace reads x φInv φVal nMin current ν)) ∧
    (polishedCall reads x φInv φVal nMin current = current ↔
      ¬ ∃ ν, CanReplace reads x φInv φVal nMin current ν) ∧
    (UniquelyAlignedAt reads x →
      (∑ ν ∈ (pileup reads x).toFinset, (count reads x ν : ℝ)) =
        fractionalDepth reads x) ∧
    (UniquelyAlignedAt reads x → (1 / 2 : ℝ) ≤ φVal →
      ∀ ν μ, Valid reads x φVal nMin ν → Valid reads x φVal nMin μ → ν = μ) ∧
    (∀ ν ∈ pileup reads x,
      φInv * fractionalDepth reads x ≤ (count reads x ν : ℝ) →
      (count reads x ν : ℝ) ≤ max (φVal * fractionalDepth reads x) (nMin : ℝ) →
      ¬ Valid reads x φVal nMin ν ∧ ¬ Invalid reads x φInv ν ∧
        polishedCall reads x φInv φVal nMin current = current) ∧
    (∀ alignments ∈ reads, ∀ sites : Fin alignments.length → ℕ,
      (∀ i, (trimmedToken alignments[i] (sites i)).isSome = true) →
      (∑ i : Fin alignments.length,
        depthContribution alignments.length alignments[i] (sites i)) = 1)

end WantedExt.Biology.FractionalDepthPileupPolishingWanted
