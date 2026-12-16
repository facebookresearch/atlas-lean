/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.KWWeightedCancellation
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.ShermanProductFormula

/-!

# Buckets for edge-weighted twisted Kac-Ward matrices

Closed walks of edge-weighted twisted Kac-Ward matrices split by a dart, with and without masking.

## i. Overview

As for the uniform matrix, the closed walks of length `n + 1` of an edge-weighted twisted Kac-Ward
matrix are grouped by whether they visit a dart `e` or its reverse. By Lemma 5 and reversal symmetry
the loop sum is `2 · bucketE + bucketN`, also when a reversal-closed set of darts is masked.

## ii. Key results

- `ons_weightedPhaseBucketE` : walks through `e` but not its reverse
- `ons_weightedPhaseBucketN` : walks avoiding both
- `ons_KWmatWeightedPhase_mask_loopSum_two_bucket` : the masked loop sum is `2 · bucketE + bucketN`

## iii. Table of contents

- A. Buckets
- B. Two-bucket identities

## iv. References

- S. Sherman, *Combinatorial aspects of the Ising model for ferromagnetism. I. A conjecture of
  Feynman on paths and graphs*, J. Math. Phys. 1 (1960) 202-217

-/

@[expose] public section

namespace StatMech.Onsager

open Matrix BigOperators

/-! ## A. Buckets -/

/-- The total edge-weighted twisted Kac-Ward weight of closed walks of length `n + 1` visiting `e`
but not its reverse. -/
noncomputable def ons_weightedPhaseBucketE
    (L : ℕ) [NeZero L]
    (weight : Sym2 (ZMod L × ZMod L) → ℂ)
    (omega : ℂ) (a b : Fin 2)
    (e : ons_Dart L) (n : ℕ) : ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d : Fin (n + 1) → ons_Dart L =>
      (∃ i, d i = e) ∧ ¬ (∃ j, d j = ons_dartRev L e)),
    ons_loopWeight (ons_KWmatWeightedPhase L weight omega
      (ons_spinPhase L a) (ons_spinPhase L b)) d

/-- The total edge-weighted twisted Kac-Ward weight of closed walks of length `n + 1` visiting
neither `e` nor its reverse. -/
noncomputable def ons_weightedPhaseBucketN
    (L : ℕ) [NeZero L]
    (weight : Sym2 (ZMod L × ZMod L) → ℂ)
    (omega : ℂ) (a b : Fin 2)
    (e : ons_Dart L) (n : ℕ) : ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d : Fin (n + 1) → ons_Dart L =>
      ¬ (∃ i, d i = e) ∧ ¬ (∃ j, d j = ons_dartRev L e)),
    ons_loopWeight (ons_KWmatWeightedPhase L weight omega
      (ons_spinPhase L a) (ons_spinPhase L b)) d

/-- As `ons_weightedPhaseBucketE`, with the darts of `forbidden` masked. -/
noncomputable def ons_maskWeightedPhaseBucketE
    (L : ℕ) [NeZero L]
    (weight : Sym2 (ZMod L × ZMod L) → ℂ)
    (omega : ℂ) (a b : Fin 2)
    (forbidden : Finset (ons_Dart L)) (e : ons_Dart L) (n : ℕ) : ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d : Fin (n + 1) → ons_Dart L =>
      (∃ i, d i = e) ∧ ¬ (∃ j, d j = ons_dartRev L e)),
    ons_loopWeight
      (ons_maskMatrix forbidden (ons_KWmatWeightedPhase L weight omega
        (ons_spinPhase L a) (ons_spinPhase L b))) d

/-- As `ons_weightedPhaseBucketN`, with the darts of `forbidden` masked. -/
noncomputable def ons_maskWeightedPhaseBucketN
    (L : ℕ) [NeZero L]
    (weight : Sym2 (ZMod L × ZMod L) → ℂ)
    (omega : ℂ) (a b : Fin 2)
    (forbidden : Finset (ons_Dart L)) (e : ons_Dart L) (n : ℕ) : ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d : Fin (n + 1) → ons_Dart L =>
      ¬ (∃ i, d i = e) ∧ ¬ (∃ j, d j = ons_dartRev L e)),
    ons_loopWeight
      (ons_maskMatrix forbidden (ons_KWmatWeightedPhase L weight omega
        (ons_spinPhase L a) (ons_spinPhase L b))) d

/-! ## B. Two-bucket identities -/

/-- Two-bucket split of the sum of a complex-valued function `f` over a finite type `β`, for
decidable predicates `P` and `Q` on `β`: if the terms satisfying both `P` and `Q` sum to `0`, and
the terms satisfying `P` but not `Q` have the same sum as those satisfying `Q` but not `P`, then
the full sum is twice the `P`-but-not-`Q` sum plus the sum over terms satisfying neither. -/
private lemma ons_sum_eq_two_bucket_of_both_zero_of_symm
    {β : Type*} [Fintype β] (P Q : β → Prop) [DecidablePred P] [DecidablePred Q] (f : β → ℂ)
    (hboth : ∑ d with P d ∧ Q d, f d = 0)
    (hsymm : ∑ d with P d ∧ ¬ Q d, f d = ∑ d with Q d ∧ ¬ P d, f d) :
    ∑ d, f d = 2 * ∑ d with P d ∧ ¬ Q d, f d + ∑ d with ¬ P d ∧ ¬ Q d, f d := by
  have hset : Finset.univ.filter (fun d => Q d ∧ ¬ P d) =
      Finset.univ.filter (fun d => ¬ P d ∧ Q d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [hset] at hsymm
  linear_combination ons_sum_split_by_two P Q f + hboth - hsymm

lemma ons_KWmatWeightedPhase_loopSum_two_bucket
    {L : ℕ} [NeZero L] [Fact (2 < L)] {n : ℕ}
    (weight : Sym2 (ZMod L × ZMod L) → ℂ)
    (omega : ℂ) (homega : omega ^ 2 = Complex.I)
    (a b : Fin 2) (e : ons_Dart L) :
    (∑ d : Fin (n + 1) → ons_Dart L,
      ons_loopWeight (ons_KWmatWeightedPhase L weight omega
        (ons_spinPhase L a) (ons_spinPhase L b)) d) =
      2 * ons_weightedPhaseBucketE L weight omega a b e n +
        ons_weightedPhaseBucketN L weight omega a b e n :=
  ons_sum_eq_two_bucket_of_both_zero_of_symm
    (fun d : Fin (n + 1) → ons_Dart L => ∃ i, d i = e) (fun d => ∃ j, d j = ons_dartRev L e)
    (ons_loopWeight (ons_KWmatWeightedPhase L weight omega
      (ons_spinPhase L a) (ons_spinPhase L b)))
    (ons_loopSum_KWmatWeightedPhase_both_zero n weight omega homega a b e)
    (ons_loopSum_KWmatWeightedPhase_symm (L := L) (n := n + 1) weight omega homega a b e)

lemma ons_KWmatWeightedPhase_mask_loopSum_two_bucket
    {L : ℕ} [NeZero L] [Fact (2 < L)] {n : ℕ}
    (weight : Sym2 (ZMod L × ZMod L) → ℂ)
    (omega : ℂ) (homega : omega ^ 2 = Complex.I)
    (a b : Fin 2) (forbidden : Finset (ons_Dart L))
    (hforbidden : ∀ d,
      ons_dartRev L d ∈ forbidden ↔ d ∈ forbidden)
    (e : ons_Dart L) :
    (∑ d : Fin (n + 1) → ons_Dart L,
      ons_loopWeight
        (ons_maskMatrix forbidden (ons_KWmatWeightedPhase L weight omega
          (ons_spinPhase L a) (ons_spinPhase L b))) d) =
      2 * ons_maskWeightedPhaseBucketE L weight omega a b forbidden e n +
        ons_maskWeightedPhaseBucketN L weight omega a b forbidden e n :=
  ons_sum_eq_two_bucket_of_both_zero_of_symm
    (fun d : Fin (n + 1) → ons_Dart L => ∃ i, d i = e) (fun d => ∃ j, d j = ons_dartRev L e)
    (ons_loopWeight (ons_maskMatrix forbidden (ons_KWmatWeightedPhase L weight omega
      (ons_spinPhase L a) (ons_spinPhase L b))))
    (ons_loopSum_KWmatWeightedPhase_mask_both_zero
      n weight omega homega a b forbidden hforbidden e)
    (ons_loopSum_KWmatWeightedPhase_mask_symm (L := L) (n := n + 1) weight omega homega a b
      forbidden hforbidden e)

end StatMech.Onsager
