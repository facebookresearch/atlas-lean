/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.InformationTheory.SegmentationEntropy

/-!
# Conditional entropy of two segmentations of a genome

The inputs are lists of nonempty DNA fragments that concatenate to the **same** sequence.
For example, cutting `ACGT` as `AC | GT` is different from cutting it as `A | CGT`.
A segment label identifies an interval, not its nucleotide content: two identical substrings
at different positions are different segments. The sample is one uniform position, not one
uniform fragment. We use base-two logarithms and omit the empty genome from probability claims.

`Segmentation.layout` sends the DNA fragments to their ordered lengths. In the interval API,
`segmentLaw_apply` gives block length divided by genome length, and `positiveCellEquiv` identifies
the union intervals with the nonempty joint cells. `conditional_eq_overlap_sum` writes the defining
conditional entropy sum directly in terms of the genomic overlap lengths. `unionFormula` and
`boundaryMerge` give the entropy identities and a linear operation bound for both directions.
`distance_to_singleBases` also quantifies how much information a segmentation loses relative to
one label per base.

Source: N. Haiminen, H. Mannila and E. Terzi, *Comparing segmentations by applying randomization
techniques*, BMC Bioinformatics 8:171 (2007), Methods, “Comparing segmentations”, Lemma 1 and the
discussion of entropy distance.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Omics.SegmentationConditionalEntropy

open Composition Composition.Segmentation
open Cslib.Algorithms.Lean.SegmentationEntropy

/-- A segmentation of a DNA word (bases in `Fin 4`) is an ordered list of nonempty fragments
whose concatenation is that word. The empty word is allowed. This is the fragment representation
of the interval segmentation in Haiminen–Mannila–Terzi (2007), Methods. -/
structure Segmentation (dna : List (Fin 4)) where
  /-- The DNA fragments in genomic order (Haiminen–Mannila–Terzi, Methods, interval order). -/
  fragments : List (List (Fin 4))
  /-- Every fragment has positive length (Haiminen–Mannila–Terzi, strictly increasing cuts). -/
  positive : ∀ s ∈ fragments, 0 < s.length
  /-- Joining the fragments recovers the given DNA word (Haiminen–Mannila–Terzi, partition). -/
  reassemble : fragments.flatten = dna

variable {dna : List (Fin 4)}

/-- The interval composition of a genomic segmentation lists its fragment lengths in order;
its total is the length of the DNA word. Derived here from the interval definition in
Haiminen–Mannila–Terzi (2007), Methods. -/
def Segmentation.layout (P : Segmentation dna) : Composition dna.length where
  blocks := P.fragments.map List.length
  blocks_pos := by simpa using P.positive
  blocks_sum := by simpa using congrArg List.length P.reassemble

/-- The overlap length of fragment `i` of `P` and fragment `j` of `Q` on the same genome:
subtract the larger left boundary from the smaller right boundary, truncating at zero.
This is the interval intersection used for joint probabilities in Haiminen–Mannila–Terzi,
Methods, Lemma 1. -/
def overlapLength (P Q : Segmentation dna) (i : Fin P.layout.length)
    (j : Fin Q.layout.length) : ℕ :=
  min (Q.layout.sizeUpTo (j.val + 1)) (P.layout.sizeUpTo (i.val + 1)) -
    max (Q.layout.sizeUpTo j) (P.layout.sizeUpTo i)

/-- At a uniform position of a nonempty genome, the entropy of its fragment in `P` is the sum
of `−p ln p` over the fragments, divided by `ln 2`, with `p` the fragment length divided by the
DNA length. It is at most `log₂` of the DNA length. Source: Haiminen–Mannila–Terzi, Methods,
segmentation entropy; the formula here reads lengths from the DNA fragments. -/
theorem entropy_eq_fragment_sum [NeZero dna.length] (P : Segmentation dna) :
    entropy P.layout = (P.fragments.map fun s ↦
      Real.negMulLog ((s.length : ℝ) / dna.length)).sum / Real.log 2 ∧
      entropy P.layout ≤ Real.logb 2 dna.length := by
  obtain ⟨h₁, h₂⟩ := entropy_bounds P.layout
  exact ⟨by simp [entropy_eq_block_sum, Segmentation.layout, List.map_map, Function.comp_def],
    h₁.trans h₂⟩

/-- For two segmentations of the same nonempty genome and one uniformly sampled position,
`H(P | Q)` is the negative sum of `(o/N) log₂(o/L)` over conditioning fragments `j` and then
fragments `i` of `P`; `o` is their overlap, `L` the length of `j`, and `N` the genome length.
Disjoint fragments contribute zero. Source: Haiminen–Mannila–Terzi, Methods, conditional entropy;
the length-ratio form is derived here. -/
theorem conditional_eq_overlap_sum [NeZero dna.length] (P Q : Segmentation dna) :
    conditional P.layout Q.layout = -∑ j, ∑ i,
      ((overlapLength P Q i j : ℝ) / dna.length) *
        Real.logb 2 ((overlapLength P Q i j : ℝ) / Q.layout.blocksFun j) := by
  have hm : (jointLaw P.layout Q.layout).map Prod.fst = segmentLaw Q.layout := PMF.map_comp _ _ _
  rw [conditional, InformationTheory.finiteConditionalEntropy, hm]
  simp only [jointLaw_apply, segmentLaw_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    overlapLength]
  have hn : (dna.length : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne dna.length
  simp [div_div_div_cancel_right₀ hn]

/-- For two segmentations of one nonempty genome, a pair of fragments has positive overlap
exactly when it labels a unique block between consecutive union boundaries. The entropy of the
joint labels of a uniform position equals the entropy of that union segmentation, in bits.
Source: Haiminen–Mannila–Terzi, Methods, proof of Lemma 1, whose second step identifies the entropy
of the joint labels with the entropy of the union segmentation; the correspondence between positive
overlaps and union blocks is derived here. -/
theorem unionCells [NeZero dna.length] (P Q : Segmentation dna) :
    (∀ (i : Fin P.layout.length) (j : Fin Q.layout.length), 0 < overlapLength P Q i j ↔
      ∃! u, cell P.layout Q.layout u = (j, i)) ∧
    InformationTheory.shannonEntropy (jointLaw P.layout Q.layout) =
      entropy (refinement P.layout Q.layout) := by
  constructor
  · intro i j
    have h : (j, i) ∈ (jointLaw P.layout Q.layout).support ↔ 0 < overlapLength P Q i j := by
      rw [PMF.mem_support_iff, jointLaw_apply]
      change (↑(overlapLength P Q i j) / (dna.length : ENNReal) ≠ 0) ↔ _
      simp [ENNReal.div_eq_zero_iff, Nat.pos_iff_ne_zero]
    rw [← h, ← range_cell]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, hu, fun v hv ↦ cell_injective _ _ (hv.trans hu.symm)⟩
    · rintro ⟨u, hu, _⟩
      exact ⟨u, hu⟩
  · rw [← map_cell_segmentLaw_refinement]
    exact InformationTheory.shannonEntropy_map_of_injective _ _ (cell_injective _ _)

/-- Let `P` and `Q` cut the same nonempty DNA word and let `U` have exactly the union of their
boundary sets, including both endpoints. At one uniform position, `H(P | Q) = H(U) − H(Q)`,
`H(Q | P) = H(U) − H(P)`, and the sum of the two conditional entropies, the entropy distance,
is `2 H(U) − H(P) − H(Q)` bits. Source: Haiminen–Mannila–Terzi, Methods, Lemma 1 (the first
identity) and their definition of the entropy distance as the sum of the two conditional entropies;
the second identity applies the lemma with the segmentations exchanged, and the formula for the
distance is derived here from the two identities. -/
theorem unionFormula [NeZero dna.length] (P Q : Segmentation dna) (U : Composition dna.length)
    (hU : U.boundaries = P.layout.boundaries ∪ Q.layout.boundaries) :
    conditional P.layout Q.layout = entropy U - entropy Q.layout ∧
    conditional Q.layout P.layout = entropy U - entropy P.layout ∧
    distance P.layout Q.layout = 2 * entropy U - entropy P.layout - entropy Q.layout := by
  have hu : U = refinement P.layout Q.layout := (compositionEquiv _).injective
    (CompositionAsSet.ext (hU.trans (refinement_boundaries _ _).symm))
  subst U
  exact ⟨conditional_eq_sub _ _, by rw [conditional_eq_sub, refinement_comm Q.layout P.layout],
    distance_eq _ _⟩

/-- For two cuts of the same nonempty genome, merging their sorted right endpoints and evaluating
the block weights returns both conditional entropies in bits, `H(P | Q)` first. The combined
number of head comparisons, cursor advances and block-weight evaluations is at most
`4 (kP + kQ) − 2`, where `kP` and `kQ` are the input fragment counts. This is an operation count,
not bit complexity. Haiminen–Mannila–Terzi, Methods, Lemma 1, give linear time; the explicit
bound for these three counters is derived here. -/
theorem boundaryMerge [NeZero dna.length] (P Q : Segmentation dna) :
    let p := P.layout
    let q := Q.layout
    (evaluate p q).ret = (conditional p q, conditional q p) ∧
      (scan p q).time.1 + (scan p q).time.2 + (evaluate p q).time ≤
        4 * (p.length + q.length) - 2 := by
  obtain ⟨hc, ha, hu⟩ := scan_cost P.layout Q.layout (NeZero.pos dna.length)
  obtain ⟨he, hw⟩ := evaluate_correct P.layout Q.layout
  refine ⟨he, ?_⟩
  rw [hc, ha, hw]
  have hp := P.layout.length_pos_of_pos (NeZero.pos dna.length)
  omega

/-- For any segmentation `P` of a nonempty DNA word of length `N` and a uniform position, let
`S` put the whole word in one block and `B` put each base in its own block. In bits,
`H(P | S) = H(P)`, `H(S | P) = 0`, `H(P | B) = 0` and `H(B | P) = log₂ N − H(P)`.
Source: Haiminen–Mannila–Terzi, Methods, asymmetry examples after Lemma 1. -/
theorem extremeComparisons [NeZero dna.length] (P : Segmentation dna) :
    let p := P.layout
    let s := single dna.length (NeZero.pos dna.length)
    let b := ones dna.length
    (conditional p s = entropy p ∧ conditional s p = 0) ∧
      (conditional p b = 0 ∧ conditional b p = Real.logb 2 dna.length - entropy p) :=
  ⟨conditional_single _, conditional_ones _⟩

private theorem length_balance (ks : List ℕ) (n : ℕ) (hn : (n : ℝ) ≠ 0) :
    (ks.map fun k : ℕ ↦ Real.negMulLog ((k : ℝ) / n)).sum / Real.log 2 +
      (ks.map fun k : ℕ ↦ (k : ℝ) * Real.logb 2 k).sum / n =
      (ks.sum : ℝ) / n * Real.logb 2 n := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    by_cases hk : k = 0
    · simpa [hk] using ih
    · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      simp only [Real.negMulLog, Real.logb] at ih ⊢
      rw [Real.log_div hk' hn]
      linear_combination ih

/-- For a segmentation of a nonempty genome, its entropy distance in bits to the single-base
segmentation is `∑ L log₂ L / N`, where the sum runs over its fragments of length `L` and `N`
is genome length. Derived here from the singleton case of Haiminen–Mannila–Terzi, Methods:
this gives the distance using only the input DNA fragment lengths. -/
theorem distance_to_singleBases [NeZero dna.length] (P : Segmentation dna) :
    distance P.layout (ones dna.length) =
      (P.fragments.map fun s ↦ (s.length : ℝ) * Real.logb 2 s.length).sum / dna.length := by
  have hn : (dna.length : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne dna.length
  have h := length_balance P.layout.blocks dna.length hn
  rw [P.layout.blocks_sum, div_self hn, one_mul, ← entropy_eq_block_sum] at h
  rw [distance, (conditional_ones P.layout).1, (conditional_ones P.layout).2, zero_add]
  have e := eq_sub_of_add_eq' h
  simpa [Segmentation.layout, List.map_map, Function.comp_def] using e.symm

end Domains.Biology.Omics.SegmentationConditionalEntropy
