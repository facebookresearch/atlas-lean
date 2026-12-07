/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.AlignmentColumnConservation

/-!
# Functional impact score from family and subfamily conservation

The sequences of a protein family alignment are partitioned into subfamilies. For a
substitution at one position of a mutated protein, the specificity score is the count ratio
`ln (n_α / (n_β + 1))` of the family conservation score of
`Domains.Biology.Omics.AlignmentColumnConservation`, with the counts taken within the subfamily
that contains the mutated protein, and the functional impact score is the mean of the family
conservation score and the specificity score.

## Main results

* `functionalImpactScore`: the mean of the family conservation score and the subfamily
  specificity score of a substitution.
* `functionalImpactScore_spec`: for an alignment of `N` sequences over 21 symbols, partitioned
  into subfamilies, and a substitution `α → β` with `β ≠ α` at position `i` of a protein whose
  subfamily has `N_p` members, the score equals the family conservation score
  `ln (n_i(α) / (n_i(β) + 1))` when the family is a single subfamily, and lies between
  `-(ln N + ln N_p) / 2` and `(ln N + ln N_p) / 2`.

## References

* Boris Reva, Yevgeniy Antipin and Chris Sander,
  *Predicting the functional impact of protein mutations: application to cancer genomics*,
  Nucleic Acids Research **39** (2011), e118, Materials and Methods, equations (3), (6) and (7),
  [doi:10.1093/nar/gkr407](https://doi.org/10.1093/nar/gkr407).
-/

@[expose] public section

open scoped BigOperators

namespace Domains.Biology.Omics.FunctionalImpactScore

open Domains.Biology.Omics.AlignmentColumnConservation

variable {ι : Type*} [DecidableEq ι] {N L : ℕ}

/-- **Functional impact score from family and subfamily conservation.** An alignment `aln` of
`N` protein sequences of length `L` has the symbol `aln j i` at position `i` of sequence `j`,
one of 21 symbols (20 amino acids and a gap), and the labels `sub` partition its sequences into
subfamilies, with `p = sub k` the subfamily of the mutated protein `k`. Write `n_i(a)` for the
number of sequences with symbol `a` at position `i`, and `n_{i,p}(a)` for the number of those in
subfamily `p`. For the substitution `α → β` at position `i` of protein `k`, where
`α = aln k i` and `β ≠ α`, the result is `FIS_i(α → β) = (ΔS^c + ΔS^s) / 2`, where:

* `ΔS^c` is the family conservation score `conservationScore` of the substitution for the
  counts `n_i`, equal to `ln (n_i(α) / (n_i(β) + 1))`;
* `ΔS^s = ln (n_{i,p}(α) / (n_{i,p}(β) + 1))` is the specificity score, with natural
  logarithm and real division.

See Reva, Antipin and Sander, *Predicting the functional impact of protein mutations:
application to cancer genomics*, Materials and Methods, equations (3), (6) and (7). -/
noncomputable def functionalImpactScore (aln : Fin N → Fin L → Fin 21) (sub : Fin N → ι)
    (k : Fin N) (i : Fin L) (β : Fin 21) (hβ : aln k i ≠ β) : ℝ :=
  let n (a : Fin 21) : ℕ := (Finset.univ.filter fun j => aln j i = a).card
  let np (a : Fin 21) : ℕ := (Finset.univ.filter fun j => sub j = sub k ∧ aln j i = a).card
  have htotal : ∑ a, n a = N := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (aln j i)),
      Finset.card_univ, Fintype.card_fin]
  have hα : 0 < n (aln k i) := Finset.card_pos.2 ⟨k, by simp⟩
  (conservationScore n htotal (aln k i) β hβ hα +
    Real.log ((np (aln k i) : ℝ) / (np β + 1))) / 2

/-- **Single-subfamily case and bounds of the functional impact score.** For an alignment `aln`
of `N` sequences over 21 symbols, labels `sub` partitioning its sequences into subfamilies, and
the substitution `α → β` at position `i` of protein `k`, with `α = aln k i` and `β ≠ α`, let
`n_i` be the symbol counts at position `i` and `N_p` the number of sequences in the subfamily
`sub k`. Then:

* if every sequence is in the subfamily `sub k`, the functional impact score equals the family
  conservation score `ln (n_i(α) / (n_i(β) + 1))`;
* the functional impact score lies between `-(ln N + ln N_p) / 2` and `(ln N + ln N_p) / 2`.

The scores are those of Reva, Antipin and Sander, *Predicting the functional impact of protein
mutations: application to cancer genomics*, Materials and Methods, equations (3), (6) and (7). -/
theorem functionalImpactScore_spec (aln : Fin N → Fin L → Fin 21) (sub : Fin N → ι)
    (k : Fin N) (i : Fin L) (β : Fin 21) (hβ : aln k i ≠ β) :
    let n (a : Fin 21) : ℕ := (Finset.univ.filter fun j => aln j i = a).card
    let Np := (Finset.univ.filter fun j => sub j = sub k).card
    ((∀ j, sub j = sub k) → functionalImpactScore aln sub k i β hβ =
        Real.log ((n (aln k i) : ℝ) / (n β + 1))) ∧
      -(Real.log N + Real.log Np) / 2 ≤ functionalImpactScore aln sub k i β hβ ∧
      functionalImpactScore aln sub k i β hβ ≤ (Real.log N + Real.log Np) / 2 := by
  intro n Np
  let np (a : Fin 21) : ℕ := (Finset.univ.filter fun j => sub j = sub k ∧ aln j i = a).card
  have htotal : ∑ a, n a = N := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (aln j i)),
      Finset.card_univ, Fintype.card_fin]
  have hα : 0 < n (aln k i) := Finset.card_pos.2 ⟨k, by simp⟩
  have hptotal : ∑ a, np a = Np := by
    change _ = (Finset.univ.filter fun j => sub j = sub k).card
    rw [Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (aln j i))]
    simp only [np, Finset.filter_filter]
  have hpα : 0 < np (aln k i) := Finset.card_pos.2 ⟨k, by simp⟩
  have hfis : functionalImpactScore aln sub k i β hβ =
      (Real.log ((n (aln k i) : ℝ) / (n β + 1)) +
        Real.log ((np (aln k i) : ℝ) / (np β + 1))) / 2 := by
    rw [← conservationScore_eq_log_ratio n htotal (aln k i) β hβ hα]
    rfl
  have hc := conservationScore_bounds n htotal (aln k i) β hβ hα
  have hs := conservationScore_bounds np hptotal (aln k i) β hβ hpα
  rw [conservationScore_eq_log_ratio] at hc hs
  refine ⟨fun hall => ?_, ?_, ?_⟩
  · have hnp : np = n := by
      funext a
      simp only [np, n, hall, true_and]
    rw [hfis, hnp]
    ring
  · rw [hfis]
    linarith [hc.1, hs.1]
  · rw [hfis]
    linarith [hc.2, hs.2]

end Domains.Biology.Omics.FunctionalImpactScore
