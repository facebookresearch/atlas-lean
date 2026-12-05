/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Ring

/-!
# Cutting frequency determination score

A guide RNA paired to a candidate genomic site mismatches the site at a set `M` of positions, with
a mismatch type `t p` at each of them. Measured on a panel of singly mismatched guides, each
mismatch has a relative activity `a p (t p)` in `[0, 1]`, and the protospacer-adjacent motif of
the site has a relative activity `aPAM` in `[0, 1]`. The cutting frequency determination score of
the pair is the product of those activities, so a perfectly matched site with a canonical motif
scores `1`, a further mismatch multiplies the score by a factor in `[0, 1]`, and the score is
nonincreasing as the set of mismatched positions grows.

## Main definitions and results

* `cfdScore`: the cutting frequency determination score `aPAM * ∏ p ∈ M, a p (t p)` of a
  guide–site pair that mismatches at the positions `M`.
* `cfdScore_spec`: the score of a perfectly matched site, its range `[0, 1]`, the factor a further
  mismatch contributes, and its monotonicity in the mismatched positions.

## References

* J. G. Doench, N. Fusi, M. Sullender, M. Hegde, E. W. Vaimberg, K. F. Donovan, I. Smith,
  Z. Tothova, C. Wilen, R. Orchard, H. W. Virgin, J. Listgarten and D. E. Root, "Optimized sgRNA
  design to maximize activity and minimize off-target effects of CRISPR-Cas9", *Nature
  Biotechnology* 34 (2016), 184–191, Methods, "Cutting Frequency Determination (CFD) score", and
  Fig. 5. https://doi.org/10.1038/nbt.3437
-/

namespace Domains.Biology.ComputationalBiology.CuttingFrequencyDetermination

variable {ι τ : Type*}

/-- **Cutting frequency determination score as a product of per-mismatch activities** (Doench et
al. 2016, Methods, "Cutting Frequency Determination (CFD) score"). A guide RNA, of the twenty
positions of an SpCas9 protospacer in the source, is paired to a candidate genomic site. Let `M`
be the set of positions at which guide and site mismatch, let `t p` be the mismatch type at
position `p`, one of the twelve RNA:DNA pairings such as rG:dA, let `a p q` in `[0, 1]` be the
measured relative activity of a guide carrying the single mismatch of type `q` at position `p`,
calibrated against the perfectly matched guide, and let `aPAM` in `[0, 1]` be the relative
activity of the protospacer-adjacent motif of the site. The score of the guide–site pair is

`CFD = aPAM * ∏ p ∈ M, a p (t p)`,

with the empty product equal to `1`. The score is the activity predicted by assuming that
mismatches act independently and multiplicatively on cutting frequency, with no interaction
between positions and no dependence on the number of mismatches beyond the product. Positions
and mismatch types range over arbitrary types, of which the source's twenty positions and twelve
pairings are one choice. Its range, the factor a further mismatch contributes and its
monotonicity, for activities in `[0, 1]`, are `cfdScore_spec`. -/
@[expose] public noncomputable def cfdScore (aPAM : ℝ) (a : ι → τ → ℝ) (t : ι → τ)
    (M : Finset ι) : ℝ :=
  aPAM * ∏ p ∈ M, a p (t p)

/-- **Perfect matches, range, mismatch factors and monotonicity of the cutting frequency
determination score** (Doench et al. 2016, Methods, "Cutting Frequency Determination (CFD)
score"). Let the motif activity `aPAM` of a guide–site pair and the activities `a p (t p)` at
every position `p` lie in `[0, 1]`. Then:

1. a site with no mismatch scores `aPAM`, so a perfectly matched site with a canonical motif,
   `aPAM = 1`, scores `1`;
2. the score of the pair lies in `[0, 1]`;
3. mismatches act independently and multiplicatively: one more mismatched position multiplies the
   score by that position's activity, a factor in `[0, 1]`, with no interaction with the other
   positions and no dependence on their number beyond the product;
4. the score is nonincreasing as the set of mismatched positions grows. -/
public theorem cfdScore_spec [DecidableEq ι] (aPAM : ℝ) (a : ι → τ → ℝ) (t : ι → τ)
    (M : Finset ι) (haPAM : aPAM ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ p, a p (t p) ∈ Set.Icc (0 : ℝ) 1) :
    cfdScore aPAM a t ∅ = aPAM ∧
      cfdScore aPAM a t M ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ p ∉ M, cfdScore aPAM a t (insert p M) = a p (t p) * cfdScore aPAM a t M) ∧
      ∀ M' : Finset ι, M ⊆ M' → cfdScore aPAM a t M' ≤ cfdScore aPAM a t M := by
  have h0 : 0 ≤ cfdScore aPAM a t M :=
    mul_nonneg haPAM.1 (Finset.prod_nonneg fun p _ ↦ (ha p).1)
  have h1 : cfdScore aPAM a t M ≤ 1 :=
    (mul_le_of_le_one_left (Finset.prod_nonneg fun p _ ↦ (ha p).1) haPAM.2).trans
      (Finset.prod_le_one₀ (fun p _ ↦ (ha p).1) fun p _ ↦ (ha p).2)
  refine ⟨by simp [cfdScore], ⟨h0, h1⟩, fun p hp ↦ ?_, fun M' hM' ↦ ?_⟩
  · simp only [cfdScore, Finset.prod_insert hp]
    ring
  · exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod_of_subset_of_le_one₀ hM' (fun p _ ↦ (ha p).1) fun p _ _ ↦ (ha p).2)
      haPAM.1

end Domains.Biology.ComputationalBiology.CuttingFrequencyDetermination
