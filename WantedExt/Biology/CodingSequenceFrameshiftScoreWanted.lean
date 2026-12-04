/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Frameshift-aware score of a coding sequence alignment

A coding DNA sequence (CDS) is a word over the nucleotides `Σ_N = {A, C, G, T}`
whose length is a multiple of three, read codon by codon (`IsCDS`). An alignment
of two CDS `A`, `B` is a valid pairwise alignment (`Cslib.Algorithms.Lean.IsAlignment`)
of the two words: a list of columns with no all-gap column whose rows erase to `A`
and `B`. A codon is grouped when its three nucleotides sit in three consecutive
columns (`isGroupedCodon`).

The codons of `A` (and symmetrically of `B`) are partitioned, following Jammali et
al. (2017, Preliminaries), into in-frame matching codons (`IMset`: grouped and
aligned with a codon of the other CDS), frameshift extension codons (`FSextSet`:
grouped and aligned with three nucleotides overlapping two codons of the other CDS),
inserted/deleted codons (`InDelSet`: grouped and aligned with three gaps), and all
other codons (frameshift initiation, `isFSinitCodon`), whose nucleotides aligned with
a nucleotide of the other CDS form `MFSset`. Codons and nucleotides are identified by
the alignment column of their last nucleotide (0-indexed here; the source counts
columns from 1), so the two in-frame matching sets coincide.

Given an amino-acid substitution score applied to codons through translation
(`s_aa`, so synonymous codons score as identical), a nucleotide score `s_an`, both
symmetric, and negative gap, frameshift-opening and frameshift-extension costs, the
score of the alignment (`cds_frameshift_score`, specified by `cdsScoreFormula`) is
the in-frame matching codon sum plus, in each direction, the frameshift-extension
codon terms (half the codon score plus the extension cost), the inserted/deleted
codon gap costs, one opening cost per remaining (frameshift-initiation) codon, and
half the nucleotide score per matching nucleotide of frameshift-initiation codons.

Overlap: `CSLibExt/Algorithms/Lean/DynamicProgramming/SequenceAlignment.lean` proves
the Needleman-Wunsch/Smith-Waterman theory for `IsAlignment`; the codon partition and
the frameshift-aware score are new. The dynamic programming algorithm and its
optimality (the source's Method, Lemmas 1-2 and Theorem 1) are not stated here.

Sources: S. Jammali, E. Kuitche, A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua,
"Aligning coding sequences with frameshift extension penalties", Algorithms for
Molecular Biology 12 (2017), article 10, sections "Preliminaries: Score of CDS
alignment" and "Method": Definitions 1-4, Lemmas 1-2 and Theorem 1,
https://doi.org/10.1186/s13015-017-0101-4; preprint arXiv:1610.08809,
https://doi.org/10.48550/arXiv.1610.08809.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DynamicProgramming.SequenceAlignment
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Biology.CodingSequenceFrameshiftScoreWanted

open Cslib.Algorithms.Lean

/-- Nucleotides, indexed `0 = A`, `1 = C`, `2 = G`, `3 = T`. -/
abbrev Nucleotide := Fin 4

/-- A codon: three nucleotides. -/
abbrev Codon := Fin 3 → Nucleotide

/-- A coding DNA sequence: a word whose length is a multiple of three, read as
`S.length / 3` codons. Codon `i` (0-indexed) holds positions `3 * i`, `3 * i + 1`,
`3 * i + 2`; the source counts codons and positions from 1. -/
def IsCDS (S : List Nucleotide) : Prop :=
  S.length % 3 = 0

/-- The column holding the `p`-th nucleotide (0-indexed) of the word erasing to row
`r`, if any. -/
def colOfPos (r : List (Option Nucleotide)) (p : ℕ) : Option ℕ :=
  ((List.range r.length).filter (fun j => (r[j]?.join).isSome))[p]?

/-- The word position held at column `c` of row `r` (the number of nucleotides strictly
before `c`), if column `c` holds a nucleotide. -/
def posOfCol (r : List (Option Nucleotide)) (c : ℕ) : Option ℕ :=
  match r[c]?.join with
  | none => none
  | some _ => some (((List.range c).filter (fun j => (r[j]?.join).isSome)).length)

/-- The last column of codon `i` of the word erasing to row `rX`, if the codon is
grouped (its three nucleotides sit in three consecutive columns). -/
def groupedLastCol (rX : List (Option Nucleotide)) (i : ℕ) : Option ℕ :=
  match colOfPos rX (3 * i), colOfPos rX (3 * i + 1), colOfPos rX (3 * i + 2) with
  | some c, some c1, some c2 =>
      if c + 1 == c1 && c + 2 == c2 then some c2 else none
  | _, _, _ => none

/-- Codon `i` is grouped in row `rX`: its three nucleotides occupy three consecutive
columns. -/
def isGroupedCodon (rX : List (Option Nucleotide)) (i : ℕ) : Bool :=
  (groupedLastCol rX i).isSome

/-- Codon `i` of `X` is in-frame matching (IM) towards `Y`: grouped, with the opposite
row holding a codon of `Y` (three consecutive positions starting at a multiple of
three) in its three columns. -/
def isIMCodon (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) (i : ℕ) :
    Bool :=
  match groupedLastCol rX i with
  | none => false
  | some k =>
      let c := k - 2
      match posOfCol rY c, posOfCol rY (c + 1), posOfCol rY (c + 2) with
      | some q, some q1, some q2 =>
          decide (3 * i + 2 < X.length) && decide (q + 2 < Y.length) &&
            (q + 1 == q1 && q + 2 == q2 && q % 3 == 0)
      | _, _, _ => false

/-- Codon `i` of `X` is a frameshift extension (FSext) towards `Y`: grouped, with the
opposite row holding three nucleotides that overlap two codons of `Y` (three
consecutive positions of `Y` not starting at a multiple of three). -/
def isFSextCodon (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) (i : ℕ) :
    Bool :=
  match groupedLastCol rX i with
  | none => false
  | some k =>
      let c := k - 2
      match posOfCol rY c, posOfCol rY (c + 1), posOfCol rY (c + 2) with
      | some q, some q1, some q2 =>
          decide (3 * i + 2 < X.length) && decide (q + 2 < Y.length) &&
            (q + 1 == q1 && q + 2 == q2 && !(q % 3 == 0))
      | _, _, _ => false

/-- Codon `i` of `X` is inserted/deleted (InDel) towards `Y`: grouped and aligned with
three gap symbols. -/
def isInDelCodon (rX rY : List (Option Nucleotide)) (X : List Nucleotide) (i : ℕ) :
    Bool :=
  match groupedLastCol rX i with
  | none => false
  | some k =>
      let c := k - 2
      match rY[c]?.join, rY[c + 1]?.join, rY[c + 2]?.join with
      | none, none, none => decide (3 * i + 2 < X.length)
      | _, _, _ => false

/-- Codon `i` of `X` initiates a frameshift (FSinit) towards `Y`: any codon that is
neither in-frame matching, nor a frameshift extension, nor inserted/deleted. -/
def isFSinitCodon (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) (i : ℕ) :
    Bool :=
  !isIMCodon rX rY X Y i && !isFSextCodon rX rY X Y i && !isInDelCodon rX rY X i

/-- Column `k` is the last column of an in-frame matching codon of `X` towards `Y`. -/
def isIMCol (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) (k : ℕ) : Bool :=
  (List.range (X.length / 3 + 1)).any (fun i =>
    isIMCodon rX rY X Y i && decide (groupedLastCol rX i = some k))

/-- Column `k` is the last column of a frameshift-extension codon of `X` towards
`Y`. -/
def isFSextCol (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) (k : ℕ) :
    Bool :=
  (List.range (X.length / 3 + 1)).any (fun i =>
    isFSextCodon rX rY X Y i && decide (groupedLastCol rX i = some k))

/-- Column `k` is the last column of an inserted/deleted codon of `X` towards `Y`. -/
def isInDelCol (rX rY : List (Option Nucleotide)) (X : List Nucleotide) (k : ℕ) : Bool :=
  (List.range (X.length / 3 + 1)).any (fun i =>
    isInDelCodon rX rY X i && decide (groupedLastCol rX i = some k))

/-- The set `IM_{X → Y}` of last columns of in-frame matching codons of `X`. -/
def IMset (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) : Finset ℕ :=
  (Finset.range rX.length).filter (fun k => isIMCol rX rY X Y k = true)

/-- The set `FSext_{X → Y}` of last columns of frameshift-extension codons of `X`. -/
def FSextSet (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) : Finset ℕ :=
  (Finset.range rX.length).filter (fun k => isFSextCol rX rY X Y k = true)

/-- The set `InDel_{X → Y}` of last columns of inserted/deleted codons of `X`. -/
def InDelSet (rX rY : List (Option Nucleotide)) (X : List Nucleotide) : Finset ℕ :=
  (Finset.range rX.length).filter (fun k => isInDelCol rX rY X k = true)

/-- Column `c` holds a matching nucleotide of a frameshift-initiation codon (MFS): both
rows hold nucleotides and the `X` nucleotide belongs to an FSinit codon of `X`. -/
def isMFSCol (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) (c : ℕ) : Bool :=
  match rX[c]?.join, rY[c]?.join with
  | some _, some _ =>
      match posOfCol rX c, posOfCol rY c with
      | some p, some q =>
          decide (p < X.length) && decide (q < Y.length) &&
            isFSinitCodon rX rY X Y (p / 3)
      | _, _ => false
  | _, _ => false

/-- The set `MFS_{X → Y}` of columns holding matching nucleotides of
frameshift-initiation codons of `X`. -/
def MFSset (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide) : Finset ℕ :=
  (Finset.range rX.length).filter (fun k => isMFSCol rX rY X Y k = true)

/-- The triple of nucleotides in row `r` at columns `k - 2`, `k - 1`, `k` (the `A`
default is taken outside the row and at gaps; the score only reads windows without
gaps). -/
def windowCodon (r : List (Option Nucleotide)) (k : ℕ) : Codon :=
  fun j => ((r[k - 2 + j.val]?.join).getD 0)

/-- The nucleotide in row `r` at column `k` (the `A` default at gaps and outside the
row; the score only reads nucleotides). -/
def nucAt (r : List (Option Nucleotide)) (k : ℕ) : Nucleotide :=
  (r[k]?.join).getD 0

/-- The codon substitution score: the amino-acid score `sAA` applied through
`translate`, so synonymous codons score as identical. -/
def s_aa {AA : Type*} (sAA : AA → AA → ℚ) (translate : Codon → AA) (c d : Codon) : ℚ :=
  sAA (translate c) (translate d)

/-- The `X → Y` bracket of the score: frameshift-extension codon terms, inserted/deleted
codon gap costs, one opening cost per remaining codon of `X`, and matching-nucleotide
terms. -/
def cdsDirScore {AA : Type*} (rX rY : List (Option Nucleotide)) (X Y : List Nucleotide)
    (translate : Codon → AA) (sAA : AA → AA → ℚ)
    (s_an : Nucleotide → Nucleotide → ℚ) (gap fs_open fs_extend : ℚ) : ℚ :=
  (∑ k ∈ FSextSet rX rY X Y,
    (s_aa sAA translate (windowCodon rX k) (windowCodon rY k) / 2 + fs_extend))
  + ((InDelSet rX rY X).card : ℚ) * gap
  + (((X.length / 3 - (IMset rX rY X Y).card - (FSextSet rX rY X Y).card -
      (InDelSet rX rY X).card : ℕ)) : ℚ) * fs_open
  + (∑ k ∈ MFSset rX rY X Y, (s_an (nucAt rX k) (nucAt rY k) / 2))

/-- The frameshift-aware score formula: the single in-frame matching codon sum plus the
two directed brackets. Rows are the two rows of the alignment `Al`. -/
def cdsScoreFormula {AA : Type*} (A B : List Nucleotide) (Al : Alignment Nucleotide)
    (translate : Codon → AA) (sAA : AA → AA → ℚ)
    (s_an : Nucleotide → Nucleotide → ℚ) (gap fs_open fs_extend : ℚ) : ℚ :=
  let rA := Al.map Prod.fst
  let rB := Al.map Prod.snd
  (∑ k ∈ IMset rA rB A B, s_aa sAA translate (windowCodon rA k) (windowCodon rB k))
  + cdsDirScore rA rB A B translate sAA s_an gap fs_open fs_extend
  + cdsDirScore rB rA B A translate sAA s_an gap fs_open fs_extend

/-- **Frameshift-aware score of a coding sequence alignment** (Jammali et al. 2017,
Preliminaries, Definition 3). For coding DNA sequences `A`, `B`, a valid alignment
`Al` of `A` and `B`, translation `translate` of codons to amino acids, a symmetric
amino-acid substitution score `sAA`, a symmetric nucleotide score `s_an`, and negative
gap, frameshift-opening and frameshift-extension costs, the score is the number
`cdsScoreFormula A B Al translate sAA s_an gap fs_open fs_extend`: the sum of
`s_aa` over the in-frame matching columns plus, in each direction, the
frameshift-extension terms (half the codon score plus `fs_extend`), the gap cost per
inserted/deleted codon, the opening cost per remaining codon, and half the nucleotide
score per matching nucleotide of frameshift-initiation codons. Codons synonymous
under `translate` score as identical by construction of `s_aa`.

Source: Jammali et al., Algorithms for Molecular Biology 12 (2017), article 10,
doi:10.1186/s13015-017-0101-4; preprint doi:10.48550/arXiv.1610.08809. -/
public def_wanted cds_frameshift_score {AA : Type*}
    (A B : List Nucleotide) (hA : IsCDS A) (hB : IsCDS B)
    (Al : Alignment Nucleotide) (hAl : IsAlignment Al A B)
    (translate : Codon → AA)
    (sAA : AA → AA → ℚ) (sAA_symm : ∀ x y, sAA x y = sAA y x)
    (s_an : Nucleotide → Nucleotide → ℚ) (san_symm : ∀ x y, s_an x y = s_an y x)
    (gap fs_open fs_extend : ℚ)
    (hgap : gap < 0) (hopen : fs_open < 0) (hextend : fs_extend < 0) :
    { s : ℚ // s = cdsScoreFormula A B Al translate sAA s_an gap fs_open fs_extend }

end WantedExt.Biology.CodingSequenceFrameshiftScoreWanted
