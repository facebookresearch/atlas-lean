/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Ribosome profiling P-site offsets

Lauria et al. (riboWaltz, 2018) locate the ribosomal P-site in ribosome-profiling reads from the
reads that overlap annotated translation initiation sites (TIS). Positions are counted in
nucleotides relative to the first nucleotide of the start codon, which is position `0`. A read is
given by the position of its 5' end and its length `L`, and its 3' end is at the 5' end plus
`L - 1`. The P-site offset of a read is the distance from one of its extremities to its P-site, and
it is estimated for each read length in two steps.

* **Flanking length.** For a flanking length `FL`, only the reads whose 5' end is at position `-FL`
  or upstream and whose 3' end is at position `FL - 1` or downstream are kept (`Read.Retained`); the
  other reads take no part in the estimate. The 5' and 3' profiles of length `L` count the kept
  reads of length `L` by the position of their 5' or 3' end.
* **Step 1.** A temporary 5' offset `t` of length `L` puts at position `-t` a maximum of the 5'
  profile over the window `[-L + FL, -FL]`, and a temporary 3' offset puts at its own position a
  maximum of the 3' profile over `[FL - 1, L - FL - 1]` (`IsTemporaryOffset5`,
  `IsTemporaryOffset3`). Assigning to each kept read the offsets of its length gives two multisets
  of read-level offsets (`readOffsets`). The optimal extremity is the 5' end when the frequency of a
  mode of the 3' read-level offsets is at most that of a mode of the 5' ones, and the 3' end
  otherwise; the optimal offset is the mode at the optimal extremity (`optimalExtremity`,
  `optimalOffset`).
* **Step 2.** A length whose temporary offset at the optimal extremity equals the optimal offset
  keeps it. Any other length takes a strict local maximum of its profile at the optimal extremity,
  seen as a function of the distance from the start codon, that is closest to the optimal offset
  (`IsCorrectedOffset`, `IsTwoStepEstimate`).
* **Accuracy at the start codon.** The in-frame positions are those divisible by `3`;
  `upstreamFrame`, `downstreamFrame` and `tisWindowFrame` are the in-frame positions of `[-15, -1]`,
  `[0, 14]` and `[-15, 14]`. For a profile `f` of P-sites relative to the start codon, the TIS
  accuracy score is the sum of `f` over `downstreamFrame` divided by its sum over `tisWindowFrame`
  (`tisAccuracyScore`). Lean's `x / 0 = 0` makes the score `0` when the second sum is `0`.

Maxima, modes and closest local maxima need not be unique, so the estimate is a predicate on its
outputs rather than a function.

## Main results

* `isTemporaryOffset3_iff`: `t` is a temporary 3' offset of length `L` exactly when `L - 1 - t` is a
  temporary 5' offset of length `L`.
* `exists_isTemporaryOffset5`, `exists_isTemporaryOffset3`: temporary offsets of length `L` exist
  when `2 * FL ≤ L`.
* `count_le_count_optimalOffset`: for modes `m5` and `m3` of the two multisets of read-level
  offsets, no value occurs more often in either multiset than the optimal offset occurs in the one
  at the optimal extremity; `optimalExtremity_congr`: the optimal extremity does not depend on the
  choice of the modes.
* `IsCorrectedOffset.eq_of_mem`: a length whose local maximum distances include the optimal offset
  gets the optimal offset; `IsCorrectedOffset.eq_or_add_eq`: two corrected offsets are equal or
  symmetric about the optimal offset.
* `exists_isTwoStepEstimate`: a two-step estimate exists for a multiset of reads that keeps some
  read and whose profiles, for the length of each kept read and at both extremities, have a strict
  local maximum.
* `tisAccuracyScore_le_one`, `tisAccuracyScore_eq_one_iff`: for a profile that is nonnegative on
  `tisWindowFrame`, the score is at most `1`; for one that is nonnegative on `upstreamFrame` and has
  a positive sum over `downstreamFrame`, the score is `1` exactly when it vanishes on
  `upstreamFrame`.
* `tisAccuracyScore_lt_of_upstream_lt`: raising the values of such a profile on `upstreamFrame`, at
  least one strictly, while keeping its values on `downstreamFrame`, strictly lowers the score.
* `tisAccuracyScore_pSiteProfile_eq_one_iff`: when some read has its P-site in `downstreamFrame`,
  the score of the P-site profile is `1` exactly when no read has its P-site in `upstreamFrame`.

## References

* F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero, *riboWaltz:
  Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS Computational
  Biology 14(8) (2018), e1006169, Design and implementation (Identification of the P-site position)
  and Results (Comparison with other tools), <https://doi.org/10.1371/journal.pcbi.1006169>.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.RibosomePSiteOffset

open Finset

/-- **Ribosome-profiling read.** A read aligned around an annotated start codon, given by the
position `fivePrime` of its 5' end relative to the first nucleotide of the start codon (position
`0`) and by its length `length` in nucleotides.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
structure Read where
  /-- The position of the read's 5' end, relative to the first nucleotide of the start codon. -/
  fivePrime : ℤ
  /-- The length of the read in nucleotides. -/
  length : ℕ
  deriving DecidableEq

namespace Read

/-- **3' end of a read.** The position `fivePrime + length - 1` of the read's 3' end: a read of
length `L` covers the `L` positions from its 5' end to its 3' end.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def threePrime (r : Read) : ℤ := r.fivePrime + r.length - 1

/-- **Reads kept by the flanking length.** For a flanking length `FL`, a read is kept for the
estimate when its 5' end is at position `-FL` or upstream and its 3' end is at position `FL - 1` or
downstream; the other reads are discarded from it. A read of length `L` is kept exactly when its 5'
end lies in `window5 L FL` (`retained_iff_mem_window5`), or equivalently its 3' end in
`window3 L FL` (`retained_iff_mem_window3`).

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def Retained (FL : ℕ) (r : Read) : Prop := r.fivePrime ≤ -(FL : ℤ) ∧ (FL : ℤ) - 1 ≤ r.threePrime

instance (FL : ℕ) : DecidablePred (Retained FL) := fun r => by
  unfold Retained; infer_instance

end Read

/-- **5' occupancy profile.** For a flanking length `FL`, a multiset `reads` and a length `L`,
`profile5 FL reads L x` is the number of kept reads (`Read.Retained`) of length `L` whose 5' end is
at position `x`, counted with multiplicity.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def profile5 (FL : ℕ) (reads : Multiset Read) (L : ℕ) (x : ℤ) : ℕ :=
  (reads.filter fun r => r.Retained FL ∧ r.length = L ∧ r.fivePrime = x).card

/-- **3' occupancy profile.** For a flanking length `FL`, a multiset `reads` and a length `L`,
`profile3 FL reads L x` is the number of kept reads (`Read.Retained`) of length `L` whose 3' end is
at position `x`, counted with multiplicity.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def profile3 (FL : ℕ) (reads : Multiset Read) (L : ℕ) (x : ℤ) : ℕ :=
  (reads.filter fun r => r.Retained FL ∧ r.length = L ∧ r.threePrime = x).card

/-- **5' search window.** The positions `[-L + FL, -FL]` over which Step 1 looks for a maximum of
the 5' profile of length `L`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def window5 (L FL : ℕ) : Finset ℤ := Icc (-(L : ℤ) + FL) (-(FL : ℤ))

/-- **3' search window.** The positions `[FL - 1, L - FL - 1]` over which Step 1 looks for a maximum
of the 3' profile of length `L`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def window3 (L FL : ℕ) : Finset ℤ := Icc ((FL : ℤ) - 1) ((L : ℤ) - FL - 1)

/-- **Temporary 5' offset.** `t` is a temporary 5' offset of length `L` when the position `-t` lies
in the 5' window and the 5' profile `f` of length `L` is maximal there: `f (-t) ≥ f x` for every `x`
in `[-L + FL, -FL]`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def IsTemporaryOffset5 (FL : ℕ) (reads : Multiset Read) (L : ℕ) (t : ℤ) : Prop :=
  -t ∈ window5 L FL ∧ ∀ x ∈ window5 L FL, profile5 FL reads L x ≤ profile5 FL reads L (-t)

instance (FL : ℕ) (reads : Multiset Read) (L : ℕ) (t : ℤ) :
    Decidable (IsTemporaryOffset5 FL reads L t) := by
  unfold IsTemporaryOffset5; infer_instance

/-- **Temporary 3' offset.** `t` is a temporary 3' offset of length `L` when the position `t` lies
in the 3' window and the 3' profile `f` of length `L` is maximal there: `f t ≥ f x` for every `x` in
`[FL - 1, L - FL - 1]`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def IsTemporaryOffset3 (FL : ℕ) (reads : Multiset Read) (L : ℕ) (t : ℤ) : Prop :=
  t ∈ window3 L FL ∧ ∀ x ∈ window3 L FL, profile3 FL reads L x ≤ profile3 FL reads L t

instance (FL : ℕ) (reads : Multiset Read) (L : ℕ) (t : ℤ) :
    Decidable (IsTemporaryOffset3 FL reads L t) := by
  unfold IsTemporaryOffset3; infer_instance

/-- **Read-level offsets.** For a flanking length `FL` and an offset `t L` of each length `L`, the
multiset of the offsets that `t` assigns to the reads of `reads` kept for `FL` (`Read.Retained`), by
their lengths. With the temporary 5' or 3' offsets as `t`, these are the source's read-level sets
`5'tPO_R` and `3'tPO_R`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def readOffsets (FL : ℕ) (reads : Multiset Read) (t : ℕ → ℤ) : Multiset ℤ :=
  (reads.filter (Read.Retained FL)).map fun r => t r.length

/-- **Mode of a multiset.** `m` is a mode of `s` when it occurs in `s` and no value occurs in `s`
more often than `m`.

Source: The modes of the read-level offsets of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T.
H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome
profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation,
Identification of the P-site position. -/
def IsMode {α : Type*} [DecidableEq α] (s : Multiset α) (m : α) : Prop :=
  m ∈ s ∧ ∀ y, s.count y ≤ s.count m

/-- **Read extremity.** The 5' or the 3' end of a read, from which an offset is measured.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
inductive Extremity
  /-- The 5' end of a read. -/
  | fivePrime
  /-- The 3' end of a read. -/
  | threePrime
  deriving DecidableEq

/-- **Choice by extremity.** `e.pick a b` is `a` for the 5' end and `b` for the 3' end.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def Extremity.pick {α : Type*} : Extremity → α → α → α
  | .fivePrime, a, _ => a
  | .threePrime, _, b => b

/-- **Optimal extremity.** For modes `m5` of the 5' read-level offsets `s5` and `m3` of the 3' ones
`s3`, the 5' end when the frequency of `m3` in `s3` is at most that of `m5` in `s5`, and the 3' end
otherwise: a tie goes to the 5' end.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def optimalExtremity (s5 s3 : Multiset ℤ) (m5 m3 : ℤ) : Extremity :=
  if s3.count m3 ≤ s5.count m5 then .fivePrime else .threePrime

/-- **Optimal offset.** For modes `m5` of the 5' read-level offsets `s5` and `m3` of the 3' ones
`s3`, the mode `m5` when the frequency of `m3` in `s3` is at most that of `m5` in `s5`, and `m3`
otherwise: the mode at the optimal extremity (`optimalOffset_eq_pick`), the source's `oPO`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def optimalOffset (s5 s3 : Multiset ℤ) (m5 m3 : ℤ) : ℤ :=
  if s3.count m3 ≤ s5.count m5 then m5 else m3

/-- **Occupancy profile by distance from the start codon.** The profile of length `L` at an
extremity as a function of the distance `d` from the first nucleotide of the start codon: the 5'
profile at position `-d`, or the 3' profile at position `d`. Temporary offsets at either extremity
are distances in this sense.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def extremityProfile (FL : ℕ) (reads : Multiset Read) (L : ℕ) : Extremity → ℤ → ℕ
  | .fivePrime, d => profile5 FL reads L (-d)
  | .threePrime, d => profile3 FL reads L d

/-- **Strict local maximum.** `g` has a strict local maximum at `x` when `g (x - 1) < g x` and
`g (x + 1) < g x`. Local maxima of occupancy profiles are taken in this strict sense.

Source: The local maxima of the correction step of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N.
Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in
ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and
implementation, Identification of the P-site position. -/
def IsStrictLocalMax (g : ℤ → ℕ) (x : ℤ) : Prop := g (x - 1) < g x ∧ g (x + 1) < g x

instance (g : ℤ → ℕ) (x : ℤ) : Decidable (IsStrictLocalMax g x) := by
  unfold IsStrictLocalMax; infer_instance

/-- **Local maximum distances.** The set `LMP` of the distances from the start codon at which the
occupancy profile of length `L` at extremity `e` has a strict local maximum.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def localMaxDistances (FL : ℕ) (reads : Multiset Read) (L : ℕ) (e : Extremity) : Set ℤ :=
  {d | IsStrictLocalMax (extremityProfile FL reads L e) d}

instance (FL : ℕ) (reads : Multiset Read) (L : ℕ) (e : Extremity) (d : ℤ) :
    Decidable (d ∈ localMaxDistances FL reads L e) := by
  unfold localMaxDistances; rw [Set.mem_ofPred_eq]; infer_instance

/-- **Corrected offset.** For a set `lmp` of local maximum distances, the optimal offset `o` and a
temporary offset `t`, `c` is a corrected offset when `c = t` if `t = o`, and otherwise `c ∈ lmp` and
`|c - o| ≤ |x - o|` for every `x ∈ lmp`: a local maximum closest to the optimal offset.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def IsCorrectedOffset (lmp : Set ℤ) (o t c : ℤ) : Prop :=
  (t = o → c = t) ∧ (t ≠ o → c ∈ lmp ∧ ∀ x ∈ lmp, |c - o| ≤ |x - o|)

/-- **Two-step P-site offset estimate.** Only the reads kept for the flanking length `FL`
(`Read.Retained`) enter it: `t5` and `t3` give temporary 5' and 3' offsets of the length of every
kept read of `reads`, `m5` and `m3` are modes of the read-level offsets `readOffsets FL reads t5`
and `readOffsets FL reads t3`, and, for the length `L` of every kept read, `c L` is a corrected
offset (`IsCorrectedOffset`) for the local maximum distances of the profile of length `L` at the
optimal extremity, the optimal offset, and the temporary offset of length `L` at the optimal
extremity.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
structure IsTwoStepEstimate (FL : ℕ) (reads : Multiset Read) (t5 t3 : ℕ → ℤ) (m5 m3 : ℤ)
    (c : ℕ → ℤ) : Prop where
  /-- `t5` gives a temporary 5' offset of the length of each kept read. -/
  temporary5 : ∀ r ∈ reads, r.Retained FL → IsTemporaryOffset5 FL reads r.length (t5 r.length)
  /-- `t3` gives a temporary 3' offset of the length of each kept read. -/
  temporary3 : ∀ r ∈ reads, r.Retained FL → IsTemporaryOffset3 FL reads r.length (t3 r.length)
  /-- `m5` is a mode of the 5' read-level offsets. -/
  mode5 : IsMode (readOffsets FL reads t5) m5
  /-- `m3` is a mode of the 3' read-level offsets. -/
  mode3 : IsMode (readOffsets FL reads t3) m3
  /-- `c` gives a corrected offset of the length of each kept read at the optimal extremity. -/
  corrected : ∀ r ∈ reads, r.Retained FL → IsCorrectedOffset
    (localMaxDistances FL reads r.length
      (optimalExtremity (readOffsets FL reads t5) (readOffsets FL reads t3) m5 m3))
    (optimalOffset (readOffsets FL reads t5) (readOffsets FL reads t3) m5 m3)
    ((optimalExtremity (readOffsets FL reads t5) (readOffsets FL reads t3) m5 m3).pick t5 t3
      r.length)
    (c r.length)

/-- **P-site of a read.** The position of the read's P-site for an offset `off L` of each length `L`
at extremity `e`: `fivePrime + off L` from the 5' end and `threePrime - off L` from the 3' end, the
offset being the distance between the extremity and the P-site.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
def pSite (e : Extremity) (off : ℕ → ℤ) (r : Read) : ℤ :=
  match e with
  | .fivePrime => r.fivePrime + off r.length
  | .threePrime => r.threePrime - off r.length

/-- **P-site profile.** The number of reads of `reads` whose P-site, for the offsets `off` at
extremity `e`, is at position `x`, counted with multiplicity.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
def pSiteProfile (e : Extremity) (off : ℕ → ℤ) (reads : Multiset Read) (x : ℤ) : ℕ :=
  (reads.filter fun r => pSite e off r = x).card

/-- **Upstream in-frame positions.** The positions of `[-15, -1]` divisible by `3`, the in-frame
positions upstream of the start codon in the window of the TIS accuracy score.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
def upstreamFrame : Finset ℤ := (Icc (-15) (-1)).filter (3 ∣ ·)

/-- **Downstream in-frame positions.** The positions of `[0, 14]` divisible by `3`, the in-frame
positions from the start codon on in the window of the TIS accuracy score.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
def downstreamFrame : Finset ℤ := (Icc 0 14).filter (3 ∣ ·)

/-- **In-frame positions of the TIS window.** The positions of `[-15, 14]` divisible by `3`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
def tisWindowFrame : Finset ℤ := (Icc (-15) 14).filter (3 ∣ ·)

variable {K : Type*} [Field K]

/-- **TIS accuracy score.** For a profile `f` of P-sites relative to the start codon, the sum of `f`
over the in-frame positions of `[0, 14]` divided by its sum over the in-frame positions of
`[-15, 14]`. With Lean's `x / 0 = 0` the score is `0` when the second sum is `0`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
def tisAccuracyScore (f : ℤ → K) : K :=
  (∑ x ∈ downstreamFrame, f x) / ∑ x ∈ tisWindowFrame, f x

/-! ### Read ends and windows -/

/-- **Kept reads have their 5' ends in the 5' window.** A read is kept for the flanking length `FL`
exactly when its 5' end lies in the 5' window `[-L + FL, -FL]` of its length `L`.

Source: The flanking length and the windows of Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N.
Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in
ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and
implementation, Identification of the P-site position. -/
theorem retained_iff_mem_window5 (FL : ℕ) (r : Read) :
    r.Retained FL ↔ r.fivePrime ∈ window5 r.length FL := by
  simp only [Read.Retained, Read.threePrime, window5, mem_Icc]
  omega

/-- **Kept reads have their 3' ends in the 3' window.** A read is kept for the flanking length `FL`
exactly when its 3' end lies in the 3' window `[FL - 1, L - FL - 1]` of its length `L`.

Source: The flanking length and the windows of Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N.
Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in
ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and
implementation, Identification of the P-site position. -/
theorem retained_iff_mem_window3 (FL : ℕ) (r : Read) :
    r.Retained FL ↔ r.threePrime ∈ window3 r.length FL := by
  simp only [Read.Retained, Read.threePrime, window3, mem_Icc]
  omega

/-- **Kept reads are at least twice the flanking length.** A read kept for the flanking length `FL`
has length at least `2 * FL`.

Source: The flanking length and the windows of Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N.
Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in
ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and
implementation, Identification of the P-site position. -/
theorem Read.Retained.two_mul_le_length {FL : ℕ} {r : Read} (h : r.Retained FL) :
    2 * FL ≤ r.length := by
  simp only [Read.Retained, Read.threePrime] at h
  omega

/-- **The 5' profile vanishes outside the 5' window.** The 5' profile of length `L` is `0` at every
position outside `window5 L FL`.

Source: The flanking length and the windows of Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N.
Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in
ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and
implementation, Identification of the P-site position. -/
theorem profile5_eq_zero_of_notMem {FL L : ℕ} {x : ℤ} (reads : Multiset Read)
    (hx : x ∉ window5 L FL) : profile5 FL reads L x = 0 := by
  simp only [profile5, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  rintro r - ⟨hr, rfl, rfl⟩
  exact hx ((retained_iff_mem_window5 FL r).1 hr)

/-- **The 3' profile vanishes outside the 3' window.** The 3' profile of length `L` is `0` at every
position outside `window3 L FL`.

Source: The flanking length and the windows of Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N.
Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in
ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and
implementation, Identification of the P-site position. -/
theorem profile3_eq_zero_of_notMem {FL L : ℕ} {x : ℤ} (reads : Multiset Read)
    (hx : x ∉ window3 L FL) : profile3 FL reads L x = 0 := by
  simp only [profile3, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  rintro r - ⟨hr, rfl, rfl⟩
  exact hx ((retained_iff_mem_window3 FL r).1 hr)

/-- **The 3' profile is the shifted 5' profile.** For each length `L`, the 3' profile at `x` equals
the 5' profile at `x - L + 1`: a read of length `L` with its 3' end at `x` has its 5' end at
`x - L + 1`.

Source: The occupancy profiles of Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H.
Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome
profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation,
Identification of the P-site position. -/
theorem profile3_eq_profile5 (FL : ℕ) (reads : Multiset Read) (L : ℕ) (x : ℤ) :
    profile3 FL reads L x = profile5 FL reads L (x - L + 1) := by
  unfold profile3 profile5
  congr 1
  refine Multiset.filter_congr fun r _ => ?_
  simp only [Read.threePrime]
  constructor
  · rintro ⟨h1, rfl, h3⟩
    exact ⟨h1, rfl, by omega⟩
  · rintro ⟨h1, rfl, h3⟩
    exact ⟨h1, rfl, by omega⟩

/-- **The 3' window is the shifted 5' window.** A position `x` lies in the 3' window of length `L`
exactly when `x - L + 1` lies in the 5' window of length `L`.

Source: The flanking length and the windows of Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N.
Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in
ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and
implementation, Identification of the P-site position. -/
theorem mem_window3_iff (L FL : ℕ) (x : ℤ) : x ∈ window3 L FL ↔ x - L + 1 ∈ window5 L FL := by
  simp only [window3, window5, mem_Icc]
  omega

/-- **Temporary 3' and 5' offsets determine each other.** On the same reads, `t` is a temporary 3'
offset of length `L` exactly when `L - 1 - t` is a temporary 5' offset of length `L`.

Source: Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G.
Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem isTemporaryOffset3_iff (FL : ℕ) (reads : Multiset Read) (L : ℕ) (t : ℤ) :
    IsTemporaryOffset3 FL reads L t ↔ IsTemporaryOffset5 FL reads L (L - 1 - t) := by
  have hneg : -((L : ℤ) - 1 - t) = t - L + 1 := by ring
  simp only [IsTemporaryOffset3, IsTemporaryOffset5, profile3_eq_profile5, hneg, mem_window3_iff]
  constructor
  · rintro ⟨ht, hmax⟩
    refine ⟨ht, fun y hy => ?_⟩
    have hyy : y + (L : ℤ) - 1 - L + 1 = y := by ring
    have h := hmax (y + L - 1) (by rw [hyy]; exact hy)
    rwa [hyy] at h
  · rintro ⟨ht, hmax⟩
    exact ⟨ht, fun y hy => hmax _ hy⟩

/-- **Temporary 5' offsets exist.** When `2 * FL ≤ L`, a temporary 5' offset of length `L` exists.

Source: Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G.
Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem exists_isTemporaryOffset5 (FL : ℕ) (reads : Multiset Read) {L : ℕ} (h : 2 * FL ≤ L) :
    ∃ t, IsTemporaryOffset5 FL reads L t := by
  have hne : (window5 L FL).Nonempty := ⟨-(FL : ℤ), by simp only [window5, mem_Icc]; omega⟩
  obtain ⟨x, hx, hmax⟩ := (window5 L FL).exists_max_image (profile5 FL reads L) hne
  exact ⟨-x, by simpa using hx, fun y hy => by simpa using hmax y hy⟩

/-- **Temporary 3' offsets exist.** When `2 * FL ≤ L`, a temporary 3' offset of length `L` exists.

Source: Step 1 of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G.
Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem exists_isTemporaryOffset3 (FL : ℕ) (reads : Multiset Read) {L : ℕ} (h : 2 * FL ≤ L) :
    ∃ t, IsTemporaryOffset3 FL reads L t := by
  obtain ⟨t, ht⟩ := exists_isTemporaryOffset5 FL reads h
  exact ⟨L - 1 - t, (isTemporaryOffset3_iff FL reads L _).2 (by simpa using ht)⟩

/-! ### Modes and the optimal offset -/

/-- **Nonempty multisets have modes.** Every nonempty multiset has a mode.

Source: The optimal offset of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem exists_isMode {α : Type*} [DecidableEq α] {s : Multiset α} (hs : s ≠ 0) :
    ∃ m, IsMode s m := by
  obtain ⟨m, hm, hmax⟩ := s.toFinset.exists_max_image s.count (Multiset.toFinset_nonempty.2 hs)
  refine ⟨m, Multiset.mem_toFinset.1 hm, fun y => ?_⟩
  by_cases hy : y ∈ s
  · exact hmax y (Multiset.mem_toFinset.2 hy)
  · rw [Multiset.count_eq_zero.2 hy]
    exact Nat.zero_le _

/-- **Modes have equal frequencies.** Two modes of a multiset occur in it equally often.

Source: The optimal offset of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem IsMode.count_eq {α : Type*} [DecidableEq α] {s : Multiset α} {m m' : α}
    (h : IsMode s m) (h' : IsMode s m') : s.count m = s.count m' :=
  le_antisymm (h'.2 m) (h.2 m')

/-- **The optimal offset is the mode at the optimal extremity.** `optimalOffset s5 s3 m5 m3` is `m5`
when the optimal extremity is the 5' end and `m3` when it is the 3' end.

Source: The optimal offset of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem optimalOffset_eq_pick (s5 s3 : Multiset ℤ) (m5 m3 : ℤ) :
    optimalOffset s5 s3 m5 m3 = (optimalExtremity s5 s3 m5 m3).pick m5 m3 := by
  unfold optimalOffset optimalExtremity
  split_ifs <;> rfl

/-- **The optimal offset is a mode at its extremity.** For modes `m5` of `s5` and `m3` of `s3`, the
optimal offset is a mode of the read-level offsets at the optimal extremity.

Source: The optimal offset of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem isMode_optimalOffset {s5 s3 : Multiset ℤ} {m5 m3 : ℤ} (h5 : IsMode s5 m5)
    (h3 : IsMode s3 m3) :
    IsMode ((optimalExtremity s5 s3 m5 m3).pick s5 s3) (optimalOffset s5 s3 m5 m3) := by
  unfold optimalExtremity optimalOffset
  split_ifs <;> assumption

/-- **The optimal offset is the more frequent mode.** For modes `m5` of `s5` and `m3` of `s3`, no
value occurs more often in `s5` or in `s3` than the optimal offset occurs in the read-level offsets
at the optimal extremity.

Source: The optimal offset of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem count_le_count_optimalOffset {s5 s3 : Multiset ℤ} {m5 m3 : ℤ} (h5 : IsMode s5 m5)
    (h3 : IsMode s3 m3) (y : ℤ) :
    s5.count y ≤ ((optimalExtremity s5 s3 m5 m3).pick s5 s3).count (optimalOffset s5 s3 m5 m3) ∧
      s3.count y ≤ ((optimalExtremity s5 s3 m5 m3).pick s5 s3).count
        (optimalOffset s5 s3 m5 m3) := by
  unfold optimalExtremity optimalOffset
  split_ifs with h
  · exact ⟨h5.2 y, (h3.2 y).trans h⟩
  · exact ⟨(h5.2 y).trans (not_le.1 h).le, h3.2 y⟩

/-- **The optimal extremity does not depend on the chosen modes.** For modes `m5`, `m5'` of `s5` and
`m3`, `m3'` of `s3`, the optimal extremities chosen with `m5`, `m3` and with `m5'`, `m3'` are equal.

Source: The optimal offset of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem optimalExtremity_congr {s5 s3 : Multiset ℤ} {m5 m5' m3 m3' : ℤ} (h5 : IsMode s5 m5)
    (h5' : IsMode s5 m5') (h3 : IsMode s3 m3) (h3' : IsMode s3 m3') :
    optimalExtremity s5 s3 m5 m3 = optimalExtremity s5 s3 m5' m3' := by
  unfold optimalExtremity
  rw [h5.count_eq h5', h3.count_eq h3']

/-! ### Local maxima and corrected offsets -/

/-- **Strict local maxima of counts are positive.** A function `g : ℤ → ℕ` is positive at each of
its strict local maxima.

Source: The local maxima of the correction step of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N.
Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in
ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Design and
implementation, Identification of the P-site position. -/
theorem IsStrictLocalMax.pos {g : ℤ → ℕ} {x : ℤ} (h : IsStrictLocalMax g x) : 0 < g x :=
  lt_of_le_of_lt (Nat.zero_le _) h.1

/-- **3' and 5' local maximum distances correspond.** On the same reads, `d` is a local maximum
distance of the 3' profile of length `L` exactly when `L - 1 - d` is one of the 5' profile of length
`L`.

Source: The correction step of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem mem_localMaxDistances_threePrime_iff (FL : ℕ) (reads : Multiset Read) (L : ℕ) (d : ℤ) :
    d ∈ localMaxDistances FL reads L .threePrime ↔
      (L : ℤ) - 1 - d ∈ localMaxDistances FL reads L .fivePrime := by
  simp only [localMaxDistances, Set.mem_ofPred_eq, IsStrictLocalMax, extremityProfile,
    profile3_eq_profile5]
  have e1 : -((L : ℤ) - 1 - d - 1) = d + 1 - L + 1 := by ring
  have e2 : -((L : ℤ) - 1 - d) = d - L + 1 := by ring
  have e3 : -((L : ℤ) - 1 - d + 1) = d - 1 - L + 1 := by ring
  rw [e1, e2, e3]
  exact And.comm

/-- **Local maximum distances are finite.** The set of local maximum distances of the profile of
length `L` at either extremity is finite.

Source: The correction step of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem localMaxDistances_finite (FL : ℕ) (reads : Multiset Read) (L : ℕ) (e : Extremity) :
    (localMaxDistances FL reads L e).Finite := by
  cases e with
  | fivePrime =>
    refine ((window5 L FL).image (fun x => -x)).finite_toSet.subset fun d hd => ?_
    have hpos := IsStrictLocalMax.pos hd
    simp only [extremityProfile] at hpos
    by_contra hnot
    have hx : -d ∉ window5 L FL := fun hx => hnot (by
      simp only [coe_image, Set.mem_image, mem_coe]
      exact ⟨-d, hx, neg_neg d⟩)
    rw [profile5_eq_zero_of_notMem reads hx] at hpos
    exact lt_irrefl 0 hpos
  | threePrime =>
    refine (window3 L FL).finite_toSet.subset fun d hd => ?_
    have hpos := IsStrictLocalMax.pos hd
    simp only [extremityProfile] at hpos
    by_contra hnot
    rw [profile3_eq_zero_of_notMem reads hnot] at hpos
    exact lt_irrefl 0 hpos

/-- **A temporary offset equal to the optimal one is kept.** When the temporary offset is the
optimal offset `o`, the corrected offsets are exactly `o`.

Source: The correction step of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem isCorrectedOffset_self_iff (lmp : Set ℤ) (o c : ℤ) :
    IsCorrectedOffset lmp o o c ↔ c = o := by
  simp [IsCorrectedOffset]

/-- **A local maximum at the optimal offset is chosen.** When the optimal offset `o` is itself a
local maximum distance, every corrected offset is `o`.

Source: The correction step of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem IsCorrectedOffset.eq_of_mem {lmp : Set ℤ} {o t c : ℤ} (h : IsCorrectedOffset lmp o t c)
    (ho : o ∈ lmp) : c = o := by
  by_cases ht : t = o
  · exact (h.1 ht).trans ht
  · have := (h.2 ht).2 o ho
    simp only [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this
    exact this

/-- **Corrected offsets agree up to reflection.** Two corrected offsets `c`, `c'` for the same data
are equal or symmetric about the optimal offset `o`: `c + c' = 2 * o`.

Source: The correction step of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem IsCorrectedOffset.eq_or_add_eq {lmp : Set ℤ} {o t c c' : ℤ}
    (h : IsCorrectedOffset lmp o t c) (h' : IsCorrectedOffset lmp o t c') :
    c = c' ∨ c + c' = 2 * o := by
  by_cases ht : t = o
  · exact Or.inl ((h.1 ht).trans (h'.1 ht).symm)
  · obtain ⟨hc, hmin⟩ := h.2 ht
    obtain ⟨hc', hmin'⟩ := h'.2 ht
    have heq : |c - o| = |c' - o| := le_antisymm (hmin c' hc') (hmin' c hc)
    rcases abs_eq_abs.1 heq with h1 | h1
    · left; linarith
    · right; linarith

/-- **Corrected offsets exist.** For a finite set `lmp` that is nonempty when `t ≠ o`, a corrected
offset exists.

Source: The correction step of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem exists_isCorrectedOffset {lmp : Set ℤ} (hfin : lmp.Finite) (o t : ℤ)
    (hne : t ≠ o → lmp.Nonempty) : ∃ c, IsCorrectedOffset lmp o t c := by
  by_cases ht : t = o
  · exact ⟨t, fun _ => rfl, fun h => absurd ht h⟩
  · obtain ⟨c, hc, hmin⟩ := hfin.toFinset.exists_min_image (fun x => |x - o|)
      (hfin.toFinset_nonempty.2 (hne ht))
    exact ⟨c, fun h => absurd h ht, fun _ =>
      ⟨hfin.mem_toFinset.1 hc, fun x hx => hmin x (hfin.mem_toFinset.2 hx)⟩⟩

/-- **Two-step estimates exist.** For a multiset of reads that keeps some read for the flanking
length `FL`, and whose profiles of the length of each kept read at both extremities have a strict
local maximum, a two-step estimate exists.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem exists_isTwoStepEstimate (FL : ℕ) {reads : Multiset Read}
    (hne : ∃ r ∈ reads, r.Retained FL)
    (hlm : ∀ r ∈ reads, r.Retained FL → ∀ e, (localMaxDistances FL reads r.length e).Nonempty) :
    ∃ t5 t3 m5 m3 c, IsTwoStepEstimate FL reads t5 t3 m5 m3 c := by
  classical
  let t5 : ℕ → ℤ := fun L => if h : ∃ t, IsTemporaryOffset5 FL reads L t then h.choose else 0
  let t3 : ℕ → ℤ := fun L => if h : ∃ t, IsTemporaryOffset3 FL reads L t then h.choose else 0
  have ht5 : ∀ r ∈ reads, r.Retained FL → IsTemporaryOffset5 FL reads r.length (t5 r.length) :=
    fun r _ hk => by
      have h := exists_isTemporaryOffset5 FL reads hk.two_mul_le_length
      simp only [t5, h, ↓reduceDIte]
      exact h.choose_spec
  have ht3 : ∀ r ∈ reads, r.Retained FL → IsTemporaryOffset3 FL reads r.length (t3 r.length) :=
    fun r _ hk => by
      have h := exists_isTemporaryOffset3 FL reads hk.two_mul_le_length
      simp only [t3, h, ↓reduceDIte]
      exact h.choose_spec
  have hs : ∀ t : ℕ → ℤ, readOffsets FL reads t ≠ 0 := fun t => by
    obtain ⟨r, hr, hk⟩ := hne
    exact Multiset.card_pos.1 (Multiset.card_pos_iff_exists_mem.2
      ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hr, hk⟩)⟩)
  obtain ⟨m5, hm5⟩ := exists_isMode (hs t5)
  obtain ⟨m3, hm3⟩ := exists_isMode (hs t3)
  set e := optimalExtremity (readOffsets FL reads t5) (readOffsets FL reads t3) m5 m3
  set o := optimalOffset (readOffsets FL reads t5) (readOffsets FL reads t3) m5 m3
  let c : ℕ → ℤ := fun L =>
    if h : ∃ c, IsCorrectedOffset (localMaxDistances FL reads L e) o (e.pick t5 t3 L) c then
      h.choose else 0
  refine ⟨t5, t3, m5, m3, c, ht5, ht3, hm5, hm3, fun r hr hk => ?_⟩
  have h : ∃ c, IsCorrectedOffset (localMaxDistances FL reads r.length e) o
      (e.pick t5 t3 r.length) c :=
    exists_isCorrectedOffset (localMaxDistances_finite FL reads r.length e) o _
      fun _ => hlm r hr hk e
  simp only [c, h, ↓reduceDIte]
  exact h.choose_spec

/-! ### P-sites and the TIS accuracy score -/

/-- **3' offsets as 5' offsets.** Assigning P-sites from the 3' end with the offsets `off` gives the
same positions as assigning them from the 5' end with the offsets `L - 1 - off L`.

Source: The P-site offsets of F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater
and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*,
PLoS Computational Biology 14(8) (2018), e1006169, Design and implementation, Identification of the
P-site position. -/
theorem pSite_threePrime (off : ℕ → ℤ) (r : Read) :
    pSite .threePrime off r = pSite .fivePrime (fun L => (L : ℤ) - 1 - off L) r := by
  simp only [pSite, Read.threePrime]
  ring

/-- **The TIS window splits at the start codon.** The in-frame positions of `[-15, 14]` are those of
`[-15, -1]` together with those of `[0, 14]`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem tisWindowFrame_eq : tisWindowFrame = upstreamFrame ∪ downstreamFrame := by
  ext x
  simp only [tisWindowFrame, upstreamFrame, downstreamFrame, mem_union, mem_filter, mem_Icc]
  omega

/-- **Upstream and downstream in-frame positions are disjoint.** No position is both an upstream and
a downstream in-frame position.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem disjoint_upstreamFrame_downstreamFrame : Disjoint upstreamFrame downstreamFrame := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [upstreamFrame, downstreamFrame, mem_filter, mem_Icc] at hx hx'
  omega

/-- **TIS accuracy score as a share of in-frame signal.** The score is `D / (U + D)`, where `U` and
`D` are the sums of the profile over the upstream and the downstream in-frame positions.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem tisAccuracyScore_eq (f : ℤ → K) :
    tisAccuracyScore f =
      (∑ x ∈ downstreamFrame, f x) / ((∑ x ∈ upstreamFrame, f x) + ∑ x ∈ downstreamFrame, f x) := by
  rw [tisAccuracyScore, tisWindowFrame_eq, sum_union disjoint_upstreamFrame_downstreamFrame]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The TIS accuracy score is nonnegative.** For a profile that is nonnegative on the in-frame
positions of `[-15, 14]`, the score is nonnegative.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem tisAccuracyScore_nonneg {f : ℤ → K} (hf : ∀ x ∈ tisWindowFrame, 0 ≤ f x) :
    0 ≤ tisAccuracyScore f :=
  div_nonneg (sum_nonneg fun x hx => hf x (by rw [tisWindowFrame_eq]; exact mem_union_right _ hx))
    (sum_nonneg hf)

/-- **The TIS accuracy score is at most one.** For a profile that is nonnegative on the in-frame
positions of `[-15, 14]`, the score is at most `1`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem tisAccuracyScore_le_one {f : ℤ → K} (hf : ∀ x ∈ tisWindowFrame, 0 ≤ f x) :
    tisAccuracyScore f ≤ 1 := by
  rw [tisAccuracyScore_eq]
  have hU : 0 ≤ ∑ x ∈ upstreamFrame, f x :=
    sum_nonneg fun x hx => hf x (by rw [tisWindowFrame_eq]; exact mem_union_left _ hx)
  have hD : 0 ≤ ∑ x ∈ downstreamFrame, f x :=
    sum_nonneg fun x hx => hf x (by rw [tisWindowFrame_eq]; exact mem_union_right _ hx)
  rcases (add_nonneg hU hD).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_one h]; linarith

/-- **The TIS accuracy score is one exactly without upstream in-frame signal.** For a profile that
is nonnegative on the upstream in-frame positions and has a positive sum over the downstream ones,
the score is `1` exactly when the profile vanishes at every upstream in-frame position.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem tisAccuracyScore_eq_one_iff {f : ℤ → K} (hf : ∀ x ∈ upstreamFrame, 0 ≤ f x)
    (hD : 0 < ∑ x ∈ downstreamFrame, f x) :
    tisAccuracyScore f = 1 ↔ ∀ x ∈ upstreamFrame, f x = 0 := by
  have hU : 0 ≤ ∑ x ∈ upstreamFrame, f x := sum_nonneg hf
  rw [tisAccuracyScore_eq, div_eq_one_iff_eq (ne_of_gt (by linarith)),
    ← sum_eq_zero_iff_of_nonneg hf]
  constructor <;> intro h <;> linarith

/-- **Upstream in-frame signal does not raise the score.** Let `f` be nonnegative on the upstream
in-frame positions with a positive sum over the downstream ones. A profile `g` that agrees with `f`
on the downstream in-frame positions and is at least `f` on the upstream ones has a score at most
that of `f`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem tisAccuracyScore_le_of_upstream_le {f g : ℤ → K} (hf : ∀ x ∈ upstreamFrame, 0 ≤ f x)
    (hD : 0 < ∑ x ∈ downstreamFrame, f x) (hdown : ∀ x ∈ downstreamFrame, g x = f x)
    (hle : ∀ x ∈ upstreamFrame, f x ≤ g x) : tisAccuracyScore g ≤ tisAccuracyScore f := by
  have hU : 0 ≤ ∑ x ∈ upstreamFrame, f x := sum_nonneg hf
  have hgD : ∑ x ∈ downstreamFrame, g x = ∑ x ∈ downstreamFrame, f x := sum_congr rfl hdown
  have hUle : ∑ x ∈ upstreamFrame, f x ≤ ∑ x ∈ upstreamFrame, g x := sum_le_sum hle
  have h1 : 0 < (∑ x ∈ upstreamFrame, f x) + ∑ x ∈ downstreamFrame, f x := by linarith
  have h2 : (∑ x ∈ upstreamFrame, f x) + ∑ x ∈ downstreamFrame, f x ≤
      (∑ x ∈ upstreamFrame, g x) + ∑ x ∈ downstreamFrame, f x := by linarith
  rw [tisAccuracyScore_eq, tisAccuracyScore_eq, hgD]
  exact div_le_div_of_nonneg_left hD.le h1 h2

/-- **More upstream in-frame signal lowers the score.** Let `f` be nonnegative on the upstream
in-frame positions with a positive sum over the downstream ones. A profile `g` that agrees with `f`
on the downstream in-frame positions, is at least `f` on the upstream ones and exceeds it at one of
them has a score below that of `f`.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem tisAccuracyScore_lt_of_upstream_lt {f g : ℤ → K} (hf : ∀ x ∈ upstreamFrame, 0 ≤ f x)
    (hD : 0 < ∑ x ∈ downstreamFrame, f x) (hdown : ∀ x ∈ downstreamFrame, g x = f x)
    (hle : ∀ x ∈ upstreamFrame, f x ≤ g x) (hlt : ∃ x ∈ upstreamFrame, f x < g x) :
    tisAccuracyScore g < tisAccuracyScore f := by
  have hU : 0 ≤ ∑ x ∈ upstreamFrame, f x := sum_nonneg hf
  have hgD : ∑ x ∈ downstreamFrame, g x = ∑ x ∈ downstreamFrame, f x := sum_congr rfl hdown
  have hUlt : ∑ x ∈ upstreamFrame, f x < ∑ x ∈ upstreamFrame, g x := sum_lt_sum hle hlt
  have h1 : 0 < (∑ x ∈ upstreamFrame, f x) + ∑ x ∈ downstreamFrame, f x := by linarith
  have h2 : (∑ x ∈ upstreamFrame, f x) + ∑ x ∈ downstreamFrame, f x <
      (∑ x ∈ upstreamFrame, g x) + ∑ x ∈ downstreamFrame, f x := by linarith
  rw [tisAccuracyScore_eq, tisAccuracyScore_eq, hgD]
  exact div_lt_div_of_pos_left hD h1 h2

/-- **P-site profiles score one exactly without upstream in-frame P-sites.** When some read of
`reads` has its P-site at a downstream in-frame position, the score of the P-site profile is `1`
exactly when no read of `reads` has its P-site at an upstream in-frame position.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy
score). -/
theorem tisAccuracyScore_pSiteProfile_eq_one_iff (e : Extremity) (off : ℕ → ℤ)
    (reads : Multiset Read) (hD : ∃ r ∈ reads, pSite e off r ∈ downstreamFrame) :
    tisAccuracyScore (fun x => (pSiteProfile e off reads x : K)) = 1 ↔
      ∀ r ∈ reads, pSite e off r ∉ upstreamFrame := by
  obtain ⟨r, hr, hrD⟩ := hD
  have hpos : 0 < ∑ x ∈ downstreamFrame, (pSiteProfile e off reads x : K) := by
    refine sum_pos' (fun x _ => Nat.cast_nonneg _) ⟨pSite e off r, hrD, ?_⟩
    exact Nat.cast_pos.2 (Multiset.card_pos_iff_exists_mem.2 ⟨r, Multiset.mem_filter.2 ⟨hr, rfl⟩⟩)
  rw [tisAccuracyScore_eq_one_iff (fun x _ => Nat.cast_nonneg _) hpos]
  simp only [Nat.cast_eq_zero, pSiteProfile, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  constructor
  · intro h r hr hU
    exact h _ hU r hr rfl
  · intro h x hx r hr hrx
    exact h r hr (hrx ▸ hx)

end Domains.Biology.Transcriptomics.RibosomePSiteOffset
