/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Mature, nascent and ambiguous reads

Sullivan et al. (2025) quantify nascent and mature RNA in single-cell and single-nucleus RNA-seq
with an index that holds, for each gene, both its mature (processed) transcripts and its nascent
(intron-retaining) transcripts, together with distinguishing flanking `k`-mers of the genome that
mask reads of external origin. A read compatible with a gene is classified by the kinds of the
gene's targets it is compatible with: *mature* when they are all mature (for example a read across
an exon–exon junction), *nascent* when they are all nascent (a read touching an intron), and
*ambiguous* when there are both (an entirely exonic read). The class counts are then combined as
mature + ambiguous for cytoplasmic (cell) RNA, nascent + ambiguous for nuclear RNA, and all three
for total RNA.

Compatibility is an input here: each read comes with the finite set of the gene's targets that it
is compatible with, however pseudoalignment and masking produced it, and a read whose set is empty
is not compatible with the gene.

## Main results

* `readClass_spec`: a read has no class exactly when it is compatible with no target of the gene;
  otherwise it is mature, nascent or ambiguous as above.
* `combinedCount_total`: the count for total RNA is the number of reads compatible with the gene.

## References

* D. K. Sullivan, K. E. Hjörleifsson, N. P. Swarna, C. Oakes, G. Holley, P. Melsted and
  L. Pachter, *Accurate quantification of nascent and mature RNAs from single-cell and
  single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Introduction and
  Figure 2, <https://doi.org/10.1093/nar/gkae1137>.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.NascentMatureReads

open Finset

-- The kind of a target of the index: a mature transcript or a nascent one.
inductive TargetKind
  | mature
  | nascent
  deriving DecidableEq

-- The class of a read compatible with a gene.
inductive ReadClass
  | mature
  | nascent
  | ambiguous
  deriving DecidableEq

-- The RNA fractions whose counts combine the read classes.
inductive RNAFraction
  | cell
  | nucleus
  | total
  deriving DecidableEq

variable {τ ρ : Type*}

/-- **Mature, nascent and ambiguous reads.** Given the kind of each target (mature or nascent)
and the finite set `S` of a gene's targets that a read is compatible with, the read has no class
(`none`) when `S` is empty, and otherwise is `mature` when every target in `S` is mature,
`nascent` when every target in `S` is nascent, and `ambiguous` when neither holds.

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Introduction and
Figure 2. -/
def readClass (kind : τ → TargetKind) (S : Finset τ) : Option ReadClass :=
  if S.Nonempty then
    if ∀ t ∈ S, kind t = .mature then some .mature
    else if ∀ t ∈ S, kind t = .nascent then some .nascent
    else some .ambiguous
  else none

/-- **Mature, nascent and ambiguous classes of compatible reads.** For the kind of each target
and the finite set `S` of a gene's targets that a read is compatible with: the read has no class
exactly when `S` is empty; it is mature exactly when `S` is nonempty and holds only mature
targets, nascent exactly when `S` is nonempty and holds only nascent targets, and ambiguous
exactly when `S` holds both a mature and a nascent target.

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Introduction and
Figure 2. -/
theorem readClass_spec (kind : τ → TargetKind) (S : Finset τ) :
    (readClass kind S = none ↔ S = ∅) ∧
    (readClass kind S = some .mature ↔ S.Nonempty ∧ ∀ t ∈ S, kind t = .mature) ∧
    (readClass kind S = some .nascent ↔ S.Nonempty ∧ ∀ t ∈ S, kind t = .nascent) ∧
    (readClass kind S = some .ambiguous ↔
      (∃ t ∈ S, kind t = .mature) ∧ ∃ t ∈ S, kind t = .nascent) := by
  have hkm : ∀ t, kind t ≠ .mature → kind t = .nascent := fun t => by cases kind t <;> simp
  have hkn : ∀ t, kind t ≠ .nascent → kind t = .mature := fun t => by cases kind t <;> simp
  unfold readClass
  split_ifs with hS hm hn
  · obtain ⟨t, ht⟩ := hS
    have hn : ¬∃ u ∈ S, kind u = .nascent := fun ⟨u, hu, h⟩ => by simp [hm u hu] at h
    exact ⟨iff_of_false (by simp) (nonempty_iff_ne_empty.mp ⟨t, ht⟩), iff_of_true rfl ⟨⟨t, ht⟩, hm⟩,
      iff_of_false (by simp) fun h => hn ⟨t, ht, h.2 t ht⟩, iff_of_false (by simp) fun h => hn h.2⟩
  · obtain ⟨t, ht⟩ := hS
    have hm' : ¬∃ u ∈ S, kind u = .mature := fun ⟨u, hu, h⟩ => by simp [hn u hu] at h
    exact ⟨iff_of_false (by simp) (nonempty_iff_ne_empty.mp ⟨t, ht⟩),
      iff_of_false (by simp) fun h => hm h.2, iff_of_true rfl ⟨⟨t, ht⟩, hn⟩,
      iff_of_false (by simp) fun h => hm' h.1⟩
  · simp only [not_forall] at hm hn
    obtain ⟨t, ht, htm⟩ := hm
    obtain ⟨u, hu, hun⟩ := hn
    exact ⟨iff_of_false (by simp) (nonempty_iff_ne_empty.mp hS),
      iff_of_false (by simp) fun h => htm (h.2 t ht),
      iff_of_false (by simp) fun h => hun (h.2 u hu),
      iff_of_true rfl ⟨⟨u, hu, hkn u hun⟩, t, ht, hkm t htm⟩⟩
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    subst he
    simp

-- The number of reads of `R` of class `c`.
def classCount (kind : τ → TargetKind) (compat : ρ → Finset τ) (R : Finset ρ) (c : ReadClass) :
    ℕ :=
  (R.filter fun r => readClass kind (compat r) = some c).card

/-- **Combined mature, nascent and ambiguous read counts.** For a finite set `R` of reads, each
with the finite set `compat r` of a gene's targets that it is compatible with, and the kind of
each target, let `M`, `N` and `A` be the numbers of reads of `R` whose `readClass` is `mature`,
`nascent` and `ambiguous`; the count for cytoplasmic (cell) RNA is `M + A`, for nuclear RNA
`N + A`, and for total RNA `M + N + A`.

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Figure 2. -/
def combinedCount (kind : τ → TargetKind) (compat : ρ → Finset τ) (R : Finset ρ) :
    RNAFraction → ℕ
  | .cell => classCount kind compat R .mature + classCount kind compat R .ambiguous
  | .nucleus => classCount kind compat R .nascent + classCount kind compat R .ambiguous
  | .total => classCount kind compat R .mature + classCount kind compat R .nascent +
      classCount kind compat R .ambiguous

/-- **The total RNA count counts the reads compatible with the gene.** For a finite set `R` of
reads, each with the finite set `compat r` of a gene's targets that it is compatible with, the
count for total RNA, mature + nascent + ambiguous, is the number of reads of `R` compatible with
at least one target of the gene.

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Figure 2. -/
theorem combinedCount_total (kind : τ → TargetKind) (compat : ρ → Finset τ) (R : Finset ρ) :
    combinedCount kind compat R .total = (R.filter fun r => (compat r).Nonempty).card := by
  simp only [combinedCount, classCount, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hnone := (readClass_spec kind (compat r)).1
  rcases h : readClass kind (compat r) with _ | c
  · have he : compat r = ∅ := hnone.mp h
    simp [he]
  · have hne : (compat r).Nonempty := nonempty_iff_ne_empty.mpr fun he => by simp_all
    cases c <;> simp [hne]

end Domains.Biology.Transcriptomics.NascentMatureReads
