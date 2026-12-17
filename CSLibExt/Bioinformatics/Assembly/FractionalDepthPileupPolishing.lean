/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Fractional-depth pileup polishing with deletion observations

This model trims both ends of a read alignment. A surviving empty span contributes a deletion
observation; an absent or trimmed span contributes nothing. `polishedCall_iff` characterizes
when the call changes, relates fractional depth to token counts for uniquely aligned reads,
and accounts for the unit of depth shared by the alignments of each read.

## References

* [R. R. Wick and K. E. Holt, *Polypolish: Short-read polishing of long-read bacterial genome
  assemblies* (Results, Implementation)][wickHolt2022polypolish].
-/

namespace WantedExt.Biology.FractionalDepthPileupPolishingWanted

@[expose] public section

inductive Base where
  | a | c | g | t
  deriving DecidableEq

/-- An observation at one assembly position: a word over the alphabet {A, C, G, T} that is
empty for a deletion, one base, or longer for an insertion. -/
abbrev Token := List Base

/-- An alignment of a read: its aligned bases in assembly orientation, without unaligned
clipping, and for each assembly position either no coverage or the half-open span of read
coordinates attributed to that position; equal span endpoints represent a covering deletion. -/
structure Alignment where
  bases : List Base
  spanAt : ℕ → Option (ℕ × ℕ)

/-- The end-trimming count of a list of bases: the number of bases in its initial run of
identical bases, plus one, and `0` for the empty list. -/
def endTrim (bases : List Base) : ℕ :=
  match bases with
  | [] => 0
  | b :: _ => (bases.takeWhile (· == b)).length + 1

/-- The trimmed observation of an alignment at position `x`: when the position is covered and
its whole span survives trimming the end-trimming count from each end of the alignment, the
bases in the span (empty for a deletion, all bases of the span for an insertion); otherwise no
observation. -/
def trimmedToken (alignment : Alignment) (x : ℕ) : Option Token :=
  match alignment.spanAt x with
  | none => none
  | some (first, last) =>
      if endTrim alignment.bases ≤ first ∧ first ≤ last ∧
          last + endTrim alignment.bases.reverse ≤ alignment.bases.length then
        some ((alignment.bases.drop first).take (last - first))
      else none

/-- The pileup at assembly position `x`: the trimmed observations at `x` of all reported
alignments of all reads, listed with multiplicity, where each inner list of `reads` is the
complete alignment collection of one read. -/
def pileup (reads : List (List Alignment)) (x : ℕ) : List Token :=
  reads.flatMap fun alignments => alignments.filterMap (trimmedToken · x)

def count (reads : List (List Alignment)) (x : ℕ) (ν : Token) : ℕ :=
  (pileup reads x).count ν

/-- One alignment's contribution to the depth at `x`: `1 / n` if it keeps an observation at `x`
after trimming (a deletion counts), and `0` otherwise, where `n` is the read's number of
reported alignments. -/
noncomputable def depthContribution (alignmentCount : ℕ) (alignment : Alignment)
    (x : ℕ) : ℝ :=
  if (trimmedToken alignment x).isSome then (1 : ℝ) / alignmentCount else 0

/-- The fractional depth at `x`: the sum, over all reads and their reported alignments, of the
alignments' depth contributions, so each alignment that keeps an observation at `x` after
trimming contributes `1 / n`, where `n` counts all reported alignments of its read, including
those not covering `x`. -/
noncomputable def fractionalDepth (reads : List (List Alignment)) (x : ℕ) : ℝ :=
  (reads.map fun alignments =>
    (alignments.map fun alignment => depthContribution alignments.length alignment x).sum).sum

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

/-- Every read with an alignment that keeps an observation at position `x` after trimming has
exactly one reported alignment. -/
def UniquelyAlignedAt (reads : List (List Alignment)) (x : ℕ) : Prop :=
  ∀ alignments ∈ reads,
    (∃ alignment ∈ alignments, (trimmedToken alignment x).isSome = true) →
      alignments.length = 1

end

-- Under unique alignment, each surviving observation contributes exactly one to the depth.
private theorem length_eq_depth {reads : List (List Alignment)} {x : ℕ}
    (hu : UniquelyAlignedAt reads x) : ((pileup reads x).length : ℝ) = fractionalDepth reads x := by
  rw [pileup, List.length_flatMap, Nat.cast_list_sum, List.map_map, fractionalDepth]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  change ((r.filterMap (trimmedToken · x)).length : ℝ) = _
  have hunit (a : Alignment) (ha : a ∈ r) : depthContribution r.length a x =
      if (trimmedToken a x).isSome then 1 else 0 := by
    unfold depthContribution
    split_ifs with hs
    · simp [hu r hr ⟨a, ha, hs⟩]
    · rfl
  rw [List.map_congr_left hunit, List.sum_map_ite]
  simp [List.map_const', List.length_filterMap_eq_countP, List.countP_eq_length_filter]

-- Counting with multiplicity partitions the pileup by its distinct tokens.
private theorem sum_count_eq_length (reads : List (List Alignment)) (x : ℕ) :
    (∑ ν ∈ (pileup reads x).toFinset, (count reads x ν : ℝ)) = (pileup reads x).length := by
  rw [← Nat.cast_sum, Nat.cast_inj]
  simpa only [count, List.count_eq_countP, beq_eq_decide] using
    List.sum_toFinset_count_eq_length (pileup reads x)

-- Two distinct valid tokens would together account for more observations than the whole pileup.
private theorem valid_unique {reads : List (List Alignment)} {x nMin : ℕ} {φVal : ℝ}
    (hφ : 0 ≤ φVal) (hMin : 0 < nMin) (hu : UniquelyAlignedAt reads x)
    (hhalf : 1 / 2 ≤ φVal) {ν μ : Token} (hν : Valid reads x φVal nMin ν)
    (hμ : Valid reads x φVal nMin μ) : ν = μ := by
  by_contra hne
  have mem_of_valid {t : Token} (ht : Valid reads x φVal nMin t) :
      t ∈ (pileup reads x).toFinset := by
    have hpos : (0 : ℝ) < count reads x t :=
      (Nat.cast_pos.mpr hMin).trans_le (le_max_right _ _) |>.trans ht
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by exact_mod_cast hpos))
  have hpair := Finset.add_le_sum (f := fun t => (count reads x t : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_of_valid hν) (mem_of_valid hμ) hne
  rw [sum_count_eq_length] at hpair
  have hbound := mul_le_mul hhalf (length_eq_depth hu).le (Nat.cast_nonneg _) hφ
  linarith only [hpair, hbound, (le_max_left _ _).trans_lt hν, (le_max_left _ _).trans_lt hμ]

-- If a replacement exists, the uniqueness condition identifies it with the chosen witness.
private theorem edit_iff {reads : List (List Alignment)} {x nMin : ℕ} {φInv φVal : ℝ}
    {current ν : Token} :
    polishedCall reads x φInv φVal nMin current = ν ∧ ν ≠ current ↔
      CanReplace reads x φInv φVal nMin current ν := by
  classical
  unfold polishedCall
  split_ifs with h
  · constructor
    · rintro ⟨rfl, -⟩
      exact h.choose_spec
    · intro hν
      exact ⟨hν.2.1 _ h.choose_spec.1, hν.2.2.1⟩
  · constructor
    · rintro ⟨rfl, hne⟩
      exact (hne rfl).elim
    · intro hν
      exact (h ⟨ν, hν⟩).elim

/-- A two-ended variant of Polypolish's fractional-depth pileup rule, for a finite collection of
aligned short reads, with every alignment reported and each read's alignment collection
nonempty. Trim the terminal homopolymer run plus one base at both ends of each alignment. Each
surviving alignment supplies an empty deletion observation, one base, or an insertion string;
its count is unweighted and its depth contribution is the reciprocal of its read's full
reported alignment count. Counts and depth use the same surviving coverage, including
deletions, which can be valid replacement calls.

For `0 < φInv < φVal` and `nMin ≥ 1`, a token is valid strictly above
`max (φVal * depth) nMin`, and invalid strictly below `φInv * depth`. Replace the current call
exactly when the replacement is the unique valid token, differs from the current call, and all
other tokens present in the pileup are invalid. Otherwise retain the current call.

With unique alignment at `x`, total counts equal fractional depth, and if also `φVal ≥ 1/2`, at
most one token is valid.
A present token between the thresholds, including equality, is neither valid nor invalid and
blocks an edit. Select one surviving covered position for each reported alignment of a read:
the `depthContribution` terms used by `fractionalDepth` sum to one over those placements.
This coverage hypothesis excludes trimmed-away sites; the sum takes one contribution per
alignment, not all covered bases or the aggregated depths of possibly overlapping sites.

Source: R. R. Wick and K. E. Holt, "Polypolish: short-read polishing of long-read bacterial genome
assemblies", PLoS Computational Biology (2022), e1009802, Results, "Implementation",
https://doi.org/10.1371/journal.pcbi.1009802. -/
public theorem polishedCall_iff (reads : List (List Alignment)) (x : ℕ)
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
      (∀ i, (trimmedToken (alignments[i.val]'i.isLt) (sites i)).isSome = true) →
      (∑ i : Fin alignments.length,
        depthContribution alignments.length (alignments[i.val]'i.isLt) (sites i)) = 1) := by
  classical
  have hkeep : polishedCall reads x φInv φVal nMin current = current ↔
      ¬ ∃ ν, CanReplace reads x φInv φVal nMin current ν := by
    unfold polishedCall
    split_ifs with h
    · simp [h, h.choose_spec.2.2.1]
    · simp [h]
  refine ⟨fun _ => edit_iff, hkeep,
    fun hu => (sum_count_eq_length reads x).trans (length_eq_depth hu),
    fun hu hh _ _ => valid_unique (hInv.trans hFractions).le hMin hu hh, ?_, ?_⟩
  · intro ν hν hlo hhi
    refine ⟨hhi.not_gt, hlo.not_gt, hkeep.mpr ?_⟩
    rintro ⟨μ, hμ⟩
    have hne : ν ≠ μ := fun he => hhi.not_gt (he ▸ hμ.1)
    exact hlo.not_gt (hμ.2.2.2 ν hν hne)
  · intro alignments ha sites hs
    have hn : (alignments.length : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hReported alignments ha))
    simp [depthContribution, hs, nsmul_eq_mul, hn]

end WantedExt.Biology.FractionalDepthPileupPolishingWanted
