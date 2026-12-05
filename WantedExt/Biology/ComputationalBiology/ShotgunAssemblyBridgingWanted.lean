/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The bridging form of Ukkonen's condition

A DNA sequence `s` is read by reads of length `L` starting at the positions listed in `T`, each read
being `UniqueLmerAbundance.lmer L s t = (s.drop t).take L`. A copy of a length-`ℓ` subsequence at a
position `c` is bridged when some read covers it together with at least one letter on each side
(`IsBridged`). Ukkonen's condition rules out reconstruction when a repeat is longer than the reads;
its bridging form replaces the length comparison by the weaker requirement that every copy of the
repeats stay unbridged, and keeps the same conclusion: another sequence of the same length carries
exactly the same reads.

Both statements assume that the repeated factors are nonempty, that the copies of the repeats
are pairwise disjoint and lie inside the sequence (through `IsInterleavedRepeatPair` and
`IsTripleRepeat`), that every read starts early enough to have its `L` letters inside the
sequence, and that `2 ≤ L`. The triple-repeat statement assumes in addition that the letters
following the first two copies differ, which is what makes the exchange of the two gaps change
the sequence. The conclusion gives a different sequence of the same length together with a list
of starting positions in it, of the same length as `T`, at which the reads are exactly the reads
observed in `s`, in the same order.

The exchange of the segments lying between the repeats is already proved for window lengths at
or below the critical length, where no read can reach across a copy, in
`Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen`
(`exists_confusable_of_interleaved` and `exists_confusable_of_tripleRepeat`). What is deferred
here is the general case, in which reads may be longer than the repeats and the exchange has to
be followed through the positions of the individual unbridged reads rather than through the
whole window multiset.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1 with Figures 4 and 5.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
public import Domains.Biology.ComputationalBiology.UniqueLmerAbundance

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)

/-- **Unbridged interleaved repeats leave the observed reads unchanged (Theorem 1).** Let the
sequence `s` carry an interleaved pair of maximal repeats `A` at the positions `t₁, t₃` and `B`
at the positions `t₂, t₄`, with both factors nonempty and the four copies pairwise disjoint and
inside `s`; let the reads have length `L` with `2 ≤ L`, start at the positions listed in `T`,
and each have its `L` letters inside `s`; and let none of the four copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, for a pair of interleaved repeats whose copies are all
unbridged. -/
theorem_wanted exists_confusable_of_unbridged_interleaved {α : Type*} {s A B : List α}
    {L t₁ t₂ t₃ t₄ : ℕ} (T : List ℕ) (hL : 2 ≤ L) (hT : ∀ t ∈ T, t + L ≤ s.length)
    (hA : A ≠ []) (hB : B ≠ []) (h : IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄)
    (hb₁ : ¬ IsBridged L T t₁ A.length) (hb₃ : ¬ IsBridged L T t₃ A.length)
    (hb₂ : ¬ IsBridged L T t₂ B.length) (hb₄ : ¬ IsBridged L T t₄ B.length) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + L ≤ s'.length) ∧
        T'.map (fun t => lmer L s' t) = T.map (fun t => lmer L s t)

/-- **An unbridged triple repeat leaves the observed reads unchanged (Theorem 1).** Let the
sequence `s` carry a triple repeat `A` at the positions `t₁, t₂, t₃`, with `A` nonempty, the
three copies pairwise disjoint and inside `s`, and the letters following the first two copies
different; let the reads have length `L` with `2 ≤ L`, start at the positions listed in `T`, and
each have its `L` letters inside `s`; and let none of the three copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, for a triple repeat whose copies are all unbridged. -/
theorem_wanted exists_confusable_of_unbridged_tripleRepeat {α : Type*} {s A : List α}
    {L t₁ t₂ t₃ : ℕ} (T : List ℕ) (hL : 2 ≤ L) (hT : ∀ t ∈ T, t + L ≤ s.length)
    (hA : A ≠ []) (h : IsTripleRepeat s A t₁ t₂ t₃)
    (hr : Cslib.Bioinformatics.Indexing.MaximalRepeats.rightChar s A t₁ ≠
      Cslib.Bioinformatics.Indexing.MaximalRepeats.rightChar s A t₂)
    (hb₁ : ¬ IsBridged L T t₁ A.length) (hb₂ : ¬ IsBridged L T t₂ A.length)
    (hb₃ : ¬ IsBridged L T t₃ A.length) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + L ≤ s'.length) ∧
        T'.map (fun t => lmer L s' t) = T.map (fun t => lmer L s t)

end WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

end
