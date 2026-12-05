/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.NascentMatureReads
public meta import Domains.Biology.Transcriptomics.NascentMatureReads

/-!
# Mature, nascent and ambiguous read tests

Executed fixtures: a gene with two mature transcripts and one nascent transcript; the class of a
read compatible with one mature transcript (as across an exon–exon junction), with the nascent
one only (as a read touching an intron), with all three (as an exonic read), with one transcript
of each kind, and with none (as a masked read); the combined counts of five such reads. Closed
checks: the theorems instantiated. Each run throws on a disagreement.
-/

namespace Domains.Biology.Transcriptomics.NascentMatureReads

/-- Targets `0` and `1` are mature transcripts of the gene and target `2` its nascent one. -/
def kind₃ (t : Fin 3) : TargetKind := if t = 2 then .nascent else .mature

#guard readClass kind₃ {0} = some .mature
#guard readClass kind₃ {0, 1} = some .mature
#guard readClass kind₃ {2} = some .nascent
#guard readClass kind₃ {0, 1, 2} = some .ambiguous
#guard readClass kind₃ {1, 2} = some .ambiguous
#guard readClass kind₃ ∅ = none

/-- Reads `0, …, 4`: across a junction, intronic, exonic, masked, and compatible with one
mature transcript and the nascent one. -/
def compat₅ : ℕ → Finset (Fin 3)
  | 0 => {0}
  | 1 => {2}
  | 2 => {0, 1, 2}
  | 4 => {1, 2}
  | _ => ∅

#guard classCount kind₃ compat₅ (Finset.range 5) .mature = 1
#guard classCount kind₃ compat₅ (Finset.range 5) .nascent = 1
#guard classCount kind₃ compat₅ (Finset.range 5) .ambiguous = 2
#guard combinedCount kind₃ compat₅ (Finset.range 5) .cell = 3
#guard combinedCount kind₃ compat₅ (Finset.range 5) .nucleus = 3
#guard combinedCount kind₃ compat₅ (Finset.range 5) .total = 4

-- The theorems, instantiated.
example : readClass kind₃ {1, 2} = some .ambiguous :=
  (readClass_spec kind₃ {1, 2}).2.2.2.mpr ⟨⟨1, by decide, by decide⟩, 2, by decide, by decide⟩

example : combinedCount kind₃ compat₅ (Finset.range 5) .total = 4 := by
  rw [combinedCount_total]
  decide

end Domains.Biology.Transcriptomics.NascentMatureReads
