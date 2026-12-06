/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.DistinguishingFlankingKmers
public meta import CSLibExt.Bioinformatics.Indexing.DistinguishingFlankingKmers

/-!
# Distinguishing flanking k-mer tests

Executed fixtures: a transcript inside a genomic stretch, flanked by one DFK on each side; the bound
`min(8 N_k, M_k)` attained with `N_k = 1` over the four-letter alphabet `Fin 4`, which also exceeds
the `6 N_k` of the proof of the source's Lemma 1; a target `k`-mer with a target neighbour on one
side, which has three DFKs there; maximality taken per occurrence in the D-list, not among shared
strings; a run of target `k`-mers covering the whole D-list sequence, which gives no DFK; boundary
cases (`k = 0`, no targets, a D-list sequence shorter than `k`); a run of target `k`-mers from
position `0` that crosses a unitig boundary, where the printed Algorithm 1 of the source adds a
target `k`-mer through its `lb = -1` sentinel and the definition does not. A transcription of
Algorithm 1 that corrects that slip, setting the leading position of a run once and extending the
run along target `k`-mers rather than one unitig at a time, is compared with
`distinguishingFlankingKmers` for `k = 1, 2, 3, 4` on every DNA sequence of length at most six as a
D-list, and on a D-list of three sequences. Closed checks: the attained bound by `decide`, and the
bounds instantiated. Each run throws on a disagreement.
-/

namespace Cslib.Bioinformatics.Indexing.DistinguishingFlankingKmers

/-- Strings as words over `Char`. -/
def ws (l : List String) : List (List Char) := l.map String.toList

-- A transcript `ACGTAC` inside the stretch `GGACGTACTT` of the D-list: `GAC` and `ACT` flank it.
#guard distinguishingFlankingKmers 3 (ws ["ACGTAC"]) (ws ["GGACGTACTT"]) =
  (ws ["GAC", "ACT"]).toFinset

/-- DNA over the four-letter alphabet `Fin 4`, with `A, C, G, T` as `0, 1, 2, 3`. -/
def dna (s : String) : List (Fin 4) :=
  s.toList.map fun c => if c = 'A' then 0 else if c = 'C' then 1 else if c = 'G' then 2 else 3

/-- A single target `3`-mer, `ACG`. -/
def T₈ : List (List (Fin 4)) := [dna "ACG"]

/-- `ACG` with every letter on its left and every letter on its right. -/
def D₈ : List (List (Fin 4)) := ["AACGA", "CACGC", "GACGG", "TACGT"].map dna

-- Eight DFKs for one target `k`-mer: the bound `min(8 N_k, M_k) = min(8, 9)` is attained, and
-- the `6 N_k` of the proof of the source's Lemma 1 fails.
#guard (kmerSet 3 T₈).card = 1
#guard (kmerSet 3 D₈).card = 9
#guard distinguishingFlankingKmers 3 T₈ D₈ =
  (["AAC", "CAC", "GAC", "TAC", "CGA", "CGC", "CGG", "CGT"].map dna).toFinset
#guard 6 * (kmerSet 3 T₈).card < (distinguishingFlankingKmers 3 T₈ D₈).card

example : (distinguishingFlankingKmers 3 T₈ D₈).card =
    min (8 * (kmerSet 3 T₈).card) (kmerSet 3 D₈).card := by
  decide

-- `ACG` is preceded by the target `3`-mer `AAC`, so at most three DFKs precede it: here
-- `CAC`, `GAC` and `TAC`.
#guard ((distinguishingFlankingKmers 3 [dna "AACG"]
  (["CACG", "GACG", "TACG", "AACG"].map dna)).filter (·.tail = (dna "ACG").dropLast)).card = 3

-- Maximality is per occurrence: `AB` in `QABR` extends to no substring of the target `ABC`, though
-- the string `AB` is contained in the longer shared string `ABC`.
#guard distinguishingFlankingKmers 2 (ws ["ABC"]) (ws ["QABR", "ABC"]) = (ws ["QA", "BR"]).toFinset

-- Every `2`-mer of `ZABC` is a target `2`-mer, though no target contains `ZABC`: no DFK.
#guard distinguishingFlankingKmers 2 (ws ["ZA", "ABC"]) (ws ["ZABC"]) = ∅

-- The run `AC`, `CG` of target `2`-mers starts at position `0` of `ACGA` and crosses a unitig
-- boundary, as `AC` is followed by both `CG` and `CT` in the target de Bruijn graph. The printed
-- Algorithm 1 sets its leading position, still `lb = -1`, again there and adds the target `2`-mer
-- `AC` as well as `GA`; the definition takes only `GA`.
#guard distinguishingFlankingKmers 2 (ws ["ACG", "ACT"]) (ws ["ACGA"]) = (ws ["GA"]).toFinset

-- Boundary cases.
#guard distinguishingFlankingKmers 0 (ws ["AC"]) (ws ["GACT"]) = ∅
#guard distinguishingFlankingKmers 2 [] (ws ["GACT"]) = ∅
#guard distinguishingFlankingKmers 3 (ws ["ACG"]) (ws ["AC"]) = ∅

/-- The loop of Algorithm 1 on the D-list sequence `seq`, corrected, run for at most `fuel` rounds:
`pos` is the current position, `lb` and `ub` the positions of the leading and trailing DFK of the
current run of target `k`-mers (`-1` while unset), `n` the number of `k`-mers of `seq`, and `inT`
tests membership among the target `k`-mers. The printed algorithm extends a run along one unitig
at a time, and its outer loop continues the run on the next unitig; when the run started at
position `0`, its `lb = -1` then reads as unset and is set again, so that it adds a target `k`-mer
as a leading DFK. Here a run is extended along target `k`-mers in one step, which ends it at the
same position, and its leading position is set once. -/
def algorithmOneGo (k : ℕ) (inT : List Char → Bool) (seq : List Char) (n : Int) :
    ℕ → Int → Int → Int → List (List Char) → List (List Char)
  | 0, _, _, _, acc => acc
  | fuel + 1, pos, lb, ub, acc =>
    let win (p : Int) : List Char := (seq.drop p.toNat).take k
    let present (p : Int) : Bool := p != n && inT (win p)
    if pos ≤ n then
      if present pos then
        let lb := if lb = -1 then pos - 1 else lb
        -- Extend the run while the next `k`-mer is a target `k`-mer.
        let stop := ((List.range (seq.length + 2)).map fun d => pos + d).find? (!present ·)
        let pos := stop.getD n
        algorithmOneGo k inT seq n fuel pos lb pos acc
      else
        let acc := if 0 ≤ lb ∧ lb ≤ ub then acc ++ [win lb] else acc
        let acc := if lb < ub ∧ ub ≤ (seq.length : Int) - k then acc ++ [win ub] else acc
        algorithmOneGo k inT seq n fuel (pos + 1) (-1) (-1) acc
    else acc

/-- Algorithm 1 of Sullivan et al. (2025), "Generate distinguishing flanking k-mers from a
D-list", run on every sequence of the D-list `D`, with the correction of `algorithmOneGo` and with
its lookup of a `k`-mer in the unitigs of the compacted de Bruijn graph replaced by membership
among the target `k`-mers. -/
def algorithmOne (k : ℕ) (T D : List (List Char)) : Finset (List Char) :=
  (D.flatMap fun seq => algorithmOneGo k (· ∈ kmerSet k T) seq ((seq.length : Int) - k + 1)
    (2 * seq.length + 4) 0 (-1) (-1) []).toFinset

/-- All words of length `n` over `A, C, G, T`. -/
def words : ℕ → List (List Char)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => ['A', 'C', 'G', 'T'].map (· :: w)

/-- All words of length at most `6` over `A, C, G, T`. -/
def shortWords : List (List Char) := (List.range 7).flatMap words

#guard shortWords.length = 5461

/-- Whether the corrected Algorithm 1 and `distinguishingFlankingKmers` agree on the targets `T`
and on each D-list made of one word of `shortWords`. -/
def agreesOnShortWords (k : ℕ) (T : List (List Char)) : Bool :=
  shortWords.all fun seq => algorithmOne k T [seq] = distinguishingFlankingKmers k T [seq]

#guard agreesOnShortWords 1 (ws ["ACG"])
#guard agreesOnShortWords 2 (ws ["ACG", "TT"])
#guard agreesOnShortWords 3 (ws ["ACGTTA", "GGTAC"])
#guard agreesOnShortWords 4 (ws ["ACGTACGT", "TTTT"])
-- A D-list of several sequences.
#guard algorithmOne 3 (ws ["ACGTTA", "GGTAC"]) (ws ["TACGTTAG", "CGGTACA", "ACGT"]) =
  distinguishingFlankingKmers 3 (ws ["ACGTTA", "GGTAC"]) (ws ["TACGTTAG", "CGGTACA", "ACGT"])

-- The bounds, instantiated.
example (k : ℕ) (T D : List (List (Fin 4))) :
    (distinguishingFlankingKmers k T D).card ≤ 8 * min (kmerSet k T).card (kmerSet k D).card :=
  (card_distinguishingFlankingKmers_le_of_card_eq_four (by simp) k T D).2.2.2

example (k : ℕ) (T D : List (List Bool)) :
    (distinguishingFlankingKmers k T D).card ≤ min (4 * (kmerSet k T).card) (kmerSet k D).card := by
  simpa using (card_distinguishingFlankingKmers_le k T D).2.2

end Cslib.Bioinformatics.Indexing.DistinguishingFlankingKmers
