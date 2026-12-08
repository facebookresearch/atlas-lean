/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Transcriptomics.AlternativeSplicingCode

/-!
# Tests for alternative splicing events and their codes

Every example uses the virtual first site `lo` at position `0` and the virtual last site `hi` at
position `100`, and transcripts whose sites lie strictly between them. A site is named by its
type and position: `t10` is a TSS at `10`, `d20` a donor at `20`, `a30` an acceptor at `30` and
`p60` a polyadenylation site at `60`.

The classical events receive the codes of the source: exon skipping `0,1-2^`, intron retention
`0,1^2-`, alternative donor `1^,2^`, alternative acceptor `1-,2-` and mutually exclusive exons
`1-2^,3-4^`; overlapping donor and acceptor variation receives `1^3-,2^4-`. Negative examples fail
the definition of an AS event one clause at a time where that is possible: for transcripts in
position order some clauses imply others, so the tests that isolate a single clause use lists out
of position order.
-/

@[expose] public section

namespace DomainsTest.Biology.Transcriptomics.AlternativeSplicingCode

open Domains.Biology.Transcriptomics.AlternativeSplicingCode
open MathlibExt.InformationTheory

/-- Virtual first site. -/
def lo : Site := ⟨0, .tss⟩
/-- Virtual last site. -/
def hi : Site := ⟨100, .pas⟩
/-- TSS at `10`. -/
def t10 : Site := ⟨10, .tss⟩
/-- TSS at `15`. -/
def t15 : Site := ⟨15, .tss⟩
/-- TSS at `30`. -/
def t30 : Site := ⟨30, .tss⟩
/-- Donor at `20`. -/
def d20 : Site := ⟨20, .donor⟩
/-- Donor at `25`. -/
def d25 : Site := ⟨25, .donor⟩
/-- Donor at `35`. -/
def d35 : Site := ⟨35, .donor⟩
/-- Donor at `40`. -/
def d40 : Site := ⟨40, .donor⟩
/-- Donor at `50`. -/
def d50 : Site := ⟨50, .donor⟩
/-- Donor at `60`. -/
def d60 : Site := ⟨60, .donor⟩
/-- Acceptor at `30`. -/
def a30 : Site := ⟨30, .acceptor⟩
/-- Acceptor at `40`. -/
def a40 : Site := ⟨40, .acceptor⟩
/-- Acceptor at `45`. -/
def a45 : Site := ⟨45, .acceptor⟩
/-- Acceptor at `50`. -/
def a50 : Site := ⟨50, .acceptor⟩
/-- Acceptor at `60`. -/
def a60 : Site := ⟨60, .acceptor⟩
/-- Acceptor at `70`. -/
def a70 : Site := ⟨70, .acceptor⟩
/-- Polyadenylation site at `40`. -/
def p40 : Site := ⟨40, .pas⟩
/-- Polyadenylation site at `60`. -/
def p60 : Site := ⟨60, .pas⟩
/-- Polyadenylation site at `70`. -/
def p70 : Site := ⟨70, .pas⟩
/-- Polyadenylation site at `80`. -/
def p80 : Site := ⟨80, .pas⟩

/-- A two-exon transcript that skips the middle exon of `incl`. -/
def skip : List Site := [t10, d20, a50, p60]
/-- A three-exon transcript with middle exon `[30, 40]`. -/
def incl : List Site := [t10, d20, a30, d40, a50, p60]
/-- A transcript that retains the intron of `skip`. -/
def retained : List Site := [t10, p60]
/-- The transcript `skip` with the donor moved from `20` to `25`. -/
def donorT : List Site := [t10, d25, a50, p60]
/-- The transcript `skip` with the acceptor moved from `50` to `45`. -/
def accS : List Site := [t10, d20, a45, p60]
/-- First transcript of a mutually exclusive exon pair, with exon `[30, 40]`. -/
def mxeS : List Site := [t10, d20, a30, d40, a70, p80]
/-- Second transcript of a mutually exclusive exon pair, with exon `[50, 60]`. -/
def mxeT : List Site := [t10, d20, a50, d60, a70, p80]
/-- First transcript of an overlapping donor and acceptor variation. -/
def overS : List Site := [t10, d20, a40, p60]
/-- Second transcript of an overlapping donor and acceptor variation. -/
def overT : List Site := [t10, d25, a45, p60]
/-- A transcript with an alternative first exon `[30, 40]`. -/
def firstT : List Site := [t30, d40, a50, p60]
/-- The transcript `skip` with the TSS moved from `10` to `15`. -/
def tssT : List Site := [t15, d20, a50, p60]
/-- A run of ten donors at positions `0` to `9`. -/
def run10 : List Site :=
  [⟨0, .donor⟩, ⟨1, .donor⟩, ⟨2, .donor⟩, ⟨3, .donor⟩, ⟨4, .donor⟩, ⟨5, .donor⟩, ⟨6, .donor⟩,
    ⟨7, .donor⟩, ⟨8, .donor⟩, ⟨9, .donor⟩]

/-! ### `IsVariable` -/

/-- The acceptor `a30` is used by `incl` only, in either order of the two transcripts. -/
example : IsVariable skip incl a30 ∧ IsVariable incl skip a30 := by
  unfold IsVariable
  decide

/-- The common donor `d20` and the unused donor `d35` are not variable. -/
example : ¬ IsVariable skip incl d20 ∧ ¬ IsVariable skip incl d35 := by
  unfold IsVariable
  decide

/-! ### `IsAltSpliceSite` -/

/-- The acceptor `a30` of the exon skipping pair is an alternative splice site. -/
example : IsAltSpliceSite skip incl a30 := by
  unfold IsAltSpliceSite IsVariable
  decide

/-- The common donor `d20` is not an alternative splice site. -/
example : ¬ IsAltSpliceSite skip incl d20 := by
  unfold IsAltSpliceSite IsVariable
  decide

/-- With an alternative first exon, the variable TSS `t10` is not an alternative splice site
(wrong type), the variable donor `d20` is not one either (it lies before the first site `t30` of
`firstT`), and the variable donor `d40` is one. -/
example : ¬ IsAltSpliceSite skip firstT t10 ∧ ¬ IsAltSpliceSite skip firstT d20 ∧
    IsAltSpliceSite skip firstT d40 := by
  unfold IsAltSpliceSite IsVariable
  decide

/-- The region is closed: the donor `d40`, used by the second transcript only, lies at the
position of the last site `a40` of the first transcript. -/
example : IsAltSpliceSite [t10, a40] [t10, d40] d40 := by
  unfold IsAltSpliceSite IsVariable
  decide

/-- The region is closed at the first site too: the donor `d20`, used by the second transcript
only, lies at the position of the first site of the first transcript, a TSS at `20`. -/
example : IsAltSpliceSite [⟨20, .tss⟩, p60] [d20, p60] d20 := by
  unfold IsAltSpliceSite IsVariable
  decide

/-- The region condition applies to both transcripts: with the transcripts exchanged, the donor
`d20` still lies before the first site `t30` of `firstT`. -/
example : ¬ IsAltSpliceSite firstT skip d20 := by
  unfold IsAltSpliceSite IsVariable
  decide

/-- An empty transcript has no region, so the variable donor `d20` is not an alternative splice
site. -/
example : ¬ IsAltSpliceSite [] [d20] d20 := by
  unfold IsAltSpliceSite IsVariable
  decide

/-! ### `IsASEvent` -/

section Events

set_option synthInstance.maxSize 4096

/-- Exon skipping: the event between the common sites `d20` and `a50`. -/
example : IsASEvent lo hi skip incl d20 a50 [a30, d40] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- Intron retention: the event between the common sites `t10` and `p60`. -/
example : IsASEvent lo hi retained skip t10 p60 [d20, a50] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- Alternative donor and alternative acceptor events. -/
example : IsASEvent lo hi skip donorT t10 a50 [d20, d25] ∧
    IsASEvent lo hi accS skip d20 p60 [a45, a50] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- Mutually exclusive exons, and overlapping donor and acceptor variation. -/
example : IsASEvent lo hi mxeS mxeT d20 a70 [a30, d40, a50, d60] ∧
    IsASEvent lo hi overS overT t10 p60 [d20, d25, a40, a45] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- An alternative first exon: the event between the virtual first site and `a50`. -/
example : IsASEvent lo hi skip firstT lo a50 [t10, d20, t30, d40] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- A variation of the TSS alone holds no alternative splice site, so it is no event. -/
example : ¬ IsASEvent lo hi skip tssT lo d20 [t10, t15] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- Flanks with the common site `d20` between them do not delimit an event. -/
example : ¬ IsASEvent lo hi skip incl t10 p60 [a30, d40] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- A run holding the site `d35`, which neither transcript uses, is no event. -/
example : ¬ IsASEvent lo hi skip incl d20 a50 [a30, d35, d40] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- A run that leaves out the variable site `d40` is no event, and the flanks must come in
order. -/
example : ¬ IsASEvent lo hi skip incl d20 a50 [a30] ∧
    ¬ IsASEvent lo hi skip incl a50 d20 [a30, d40] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- Out of position order, the clause on common sites fails alone: the common donor `d35` lies
between the flanks by position but outside their blocks in both transcripts. -/
example : ¬ IsASEvent lo hi [d35, t10, d20, a50, p60] [d35, t10, d20, a30, d40, a50, p60] d20 a50
    [a30, d40] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- Out of position order, the consecutiveness clause fails alone: in the first transcript the
acceptor `a30` comes after `a50`, while every other clause holds. -/
example : ¬ IsASEvent lo hi [t10, d20, a50, a30, p60] skip d20 a50 [a30] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- The same failure with the transcripts exchanged: the consecutiveness clause fails alone in
the second transcript. -/
example : ¬ IsASEvent lo hi skip [t10, d20, a50, a30, p60] d20 a50 [a30] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- Out of position order, the maximality clause fails alone: the variable acceptor `a30` lies
between the flanks by position but outside their block in the first transcript. -/
example : ¬ IsASEvent lo hi [a30, t10, d20, a40, a50, p60] skip d20 a50 [a40] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- Out of position order, the ordering clause fails alone: the run `[d40, a30]` follows the
second transcript but not the positions. -/
example : ¬ IsASEvent lo hi skip [t10, d20, d40, a30, a50, p60] d20 a50 [d40, a30] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

end Events

/-! ### `structureTokens` -/

/-- The numbered sites of `incl` and of `skip` in the exon skipping run. -/
example : structureTokens incl [a30, d40] = [(1, .acceptor), (2, .donor)] ∧
    structureTokens skip [a30, d40] = [] := by
  decide

/-- The numbers count from the start of the run, not of the transcript's own sites. -/
example : structureTokens mxeT [a30, d40, a50, d60] = [(3, .acceptor), (4, .donor)] := by
  decide

/-! ### `structureString` -/

/-- A transcript that uses no site of the run has the structure string `0`. -/
example : structureString skip [a30, d40] = ['0'] := by
  have h : structureTokens skip [a30, d40] = [] := by decide
  simp [structureString, h]

/-- The structure string of `incl` in the exon skipping run is `1-2^`. -/
example : structureString incl [a30, d40] = ['1', '-', '2', '^'] := by
  have h : structureTokens incl [a30, d40] = [(1, .acceptor), (2, .donor)] := by decide
  simp [structureString, h, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- Numbers are written in decimal: the tenth site of a run is written `10`. -/
example : structureString [⟨9, .donor⟩] run10 = ['1', '0', '^'] := by
  have h : structureTokens [⟨9, .donor⟩] run10 = [(10, .donor)] := by decide
  simp [structureString, h, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- The symbols of polyadenylation sites: alternative last exons give `1]` and `2^3-4]`. -/
example : structureString [t10, d20, a30, p40] [p40, d50, a60, p70] = ['1', ']'] ∧
    structureString [t10, d20, a30, d50, a60, p70] [p40, d50, a60, p70] =
      ['2', '^', '3', '-', '4', ']'] := by
  have h₁ : structureTokens [t10, d20, a30, p40] [p40, d50, a60, p70] = [(1, .pas)] := by
    decide
  have h₂ : structureTokens [t10, d20, a30, d50, a60, p70] [p40, d50, a60, p70] =
      [(2, .donor), (3, .acceptor), (4, .pas)] := by
    decide
  simp [structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-! ### `asCode` -/

/-- Exon skipping has the code `0,1-2^`, whichever transcript comes first. -/
example : asCode skip incl [a30, d40] = ['0', ',', '1', '-', '2', '^'] ∧
    asCode incl skip [a30, d40] = ['0', ',', '1', '-', '2', '^'] := by
  have h₁ : structureTokens skip [a30, d40] = [] := by decide
  have h₂ : structureTokens incl [a30, d40] = [(1, .acceptor), (2, .donor)] := by decide
  simp [asCode, structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- Intron retention has the code `0,1^2-`. -/
example : asCode retained skip [d20, a50] = ['0', ',', '1', '^', '2', '-'] := by
  have h₁ : structureTokens retained [d20, a50] = [] := by decide
  have h₂ : structureTokens skip [d20, a50] = [(1, .donor), (2, .acceptor)] := by decide
  simp [asCode, structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- The alternative donor event has the code `1^,2^`, also with the transcripts exchanged, where
the second transcript holds the first site. -/
example : asCode skip donorT [d20, d25] = ['1', '^', ',', '2', '^'] ∧
    asCode donorT skip [d20, d25] = ['1', '^', ',', '2', '^'] := by
  have h₁ : structureTokens skip [d20, d25] = [(1, .donor)] := by decide
  have h₂ : structureTokens donorT [d20, d25] = [(2, .donor)] := by decide
  simp [asCode, structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- The alternative acceptor event has the code `1-,2-`. -/
example : asCode accS skip [a45, a50] = ['1', '-', ',', '2', '-'] := by
  have h₁ : structureTokens accS [a45, a50] = [(1, .acceptor)] := by decide
  have h₂ : structureTokens skip [a45, a50] = [(2, .acceptor)] := by decide
  simp [asCode, structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- Mutually exclusive exons have the code `1-2^,3-4^`. -/
example : asCode mxeS mxeT [a30, d40, a50, d60] =
    ['1', '-', '2', '^', ',', '3', '-', '4', '^'] := by
  have h₁ : structureTokens mxeS [a30, d40, a50, d60] = [(1, .acceptor), (2, .donor)] := by
    decide
  have h₂ : structureTokens mxeT [a30, d40, a50, d60] = [(3, .acceptor), (4, .donor)] := by
    decide
  simp [asCode, structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- Overlapping donor and acceptor variation has the code `1^3-,2^4-`. -/
example : asCode overS overT [d20, d25, a40, a45] =
    ['1', '^', '3', '-', ',', '2', '^', '4', '-'] := by
  have h₁ : structureTokens overS [d20, d25, a40, a45] = [(1, .donor), (3, .acceptor)] := by
    decide
  have h₂ : structureTokens overT [d20, d25, a40, a45] = [(2, .donor), (4, .acceptor)] := by
    decide
  simp [asCode, structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- The alternative first exon event has the code `1[2^,3[4^`. -/
example : asCode skip firstT [t10, d20, t30, d40] =
    ['1', '[', '2', '^', ',', '3', '[', '4', '^'] := by
  have h₁ : structureTokens skip [t10, d20, t30, d40] = [(1, .tss), (2, .donor)] := by decide
  have h₂ : structureTokens firstT [t10, d20, t30, d40] = [(3, .tss), (4, .donor)] := by
    decide
  simp [asCode, structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- The alternative donor and alternative acceptor events have different codes. -/
example : asCode skip donorT [d20, d25] ≠ asCode accS skip [a45, a50] := by
  have h₁ : structureTokens skip [d20, d25] = [(1, .donor)] := by decide
  have h₂ : structureTokens donorT [d20, d25] = [(2, .donor)] := by decide
  have h₃ : structureTokens accS [a45, a50] = [(1, .acceptor)] := by decide
  have h₄ : structureTokens skip [a45, a50] = [(2, .acceptor)] := by decide
  simp [asCode, structureString, h₁, h₂, h₃, h₄, delimitedEncode, delimitedWord,
    Nat.toDigits_eq_ite]

section Nested

set_option synthInstance.maxSize 4096

/-- Nested donor and acceptor variation: `skip` uses the outer pair `d20`, `a50` and `overT` the
inner pair `d25`, `a45`, which makes an AS event between the common sites `t10` and `p60`. -/
example : IsASEvent lo hi skip overT t10 p60 [d20, d25, a45, a50] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- The structures are ordered by their first site, not their last: nested donor and acceptor
variation has the code `1^4-,2^3-`, whichever transcript comes first. -/
example : asCode skip overT [d20, d25, a45, a50] = ['1', '^', '4', '-', ',', '2', '^', '3', '-'] ∧
    asCode overT skip [d20, d25, a45, a50] = ['1', '^', '4', '-', ',', '2', '^', '3', '-'] := by
  have h₁ : structureTokens skip [d20, d25, a45, a50] = [(1, .donor), (4, .acceptor)] := by
    decide
  have h₂ : structureTokens overT [d20, d25, a45, a50] = [(2, .donor), (3, .acceptor)] := by
    decide
  simp [asCode, structureString, h₁, h₂, delimitedEncode, delimitedWord, Nat.toDigits_eq_ite]

/-- The region clause of an AS event reads the transcripts themselves, not the extended ones: the
second transcript starts inside the exon `[30, 40]` of the first, so the variable donor `d20` and
acceptor `a30` lie before its first site, and the run before the common donor `d40` holds no
alternative splice site and is no event. -/
example : ¬ IsASEvent lo hi [t10, d20, a30, d40, a50, p60] [⟨32, .tss⟩, d40, a50, p60] lo d40
    [t10, d20, a30, ⟨32, .tss⟩] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

/-- The same failure with the transcripts exchanged: out of position order, the maximality clause
fails alone in the second transcript. -/
example : ¬ IsASEvent lo hi skip [a30, t10, d20, a40, a50, p60] d20 a50 [a40] := by
  unfold IsASEvent IsAltSpliceSite IsVariable
  decide

end Nested

end DomainsTest.Biology.Transcriptomics.AlternativeSplicingCode
