/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.PileupPolishing

/-!
# Tests for fractional-depth pileup polishing

Concrete checks over the DNA bases `A, C, G, T`, encoded as `0, 1, 2, 3 : Fin 4`. Pileup entries of
explicit alignment columns (an insertion, a deletion, a leading insertion, an empty column), end
trimming, covered positions and pileup entries at the boundaries of an alignment, and the read depth
of a read with two alignments that both cover a position, where a position that trimming drops adds
no depth. The rule is checked at position `2`, whose assembly call is `C`, on read sets of short
alignments: seven reads with `A`, one with `G` and one trimmed at `2` (the call changes to `A` under
the default thresholds; the trimmed read adds neither an entry nor depth, so the counts add up to
the depth); five reads with `A` (count equal to `n_min`, no change); seven `A` and three `G` (`G`
between the thresholds blocks the change; with the fractions swapped `G` is both valid and invalid
and still blocks it; `G` blocks it also when it is the call); eight `A` and two `G` (a count equal
to `φ_inv d` is not invalid); seven `A`, two `G`, two `T`, two `C` and one deletion (a count equal
to `φ_val d` is not valid); sixteen `A`, five `G`, five `T` and four `C` (counts just above
`φ_val d` and just below `φ_inv d`); six reads aligned to two identical copies at `0` and `10`
(fractional depth `3` at both copies and none where trimming drops both entries, full count `6`, the
call changes at both); and six such reads for each of two copies that differ at `2` and `12` (two
valid entries, no change). Polishing a whole assembly applies an insertion and a deletion, changes
three positions of another assembly, and leaves an assembly with low counts unchanged.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Assembly.PileupPolishing

open Cslib.Bioinformatics.Assembly.PileupPolishing

/-! ### Pileup entries and trimming -/

-- A deletion at the second assembly letter followed by an insertion, and a substitution at the
-- third; the read letter after the last assembly letter joins the last entry.
example : entries [((some 0 : Option (Fin 4)), some 0), (some 1, none), (none, some 2),
    (none, some 3), (some 2, some 1), (some 3, some 3), (none, some 0)] =
    [[0], [2, 3], [1], [3, 0]] := by
  decide

-- An insertion before the first assembly letter gives no entry.
example : entries [((none : Option (Fin 4)), some 2), (some 0, some 1)] = [[1]] := by decide

-- A column with neither letter inside an insertion is skipped.
example : entries [((some 0 : Option (Fin 4)), some 0), (none, none), (none, some 1)] =
    [[0, 1]] := by
  decide

example : entries ([] : List (Option (Fin 4) × Option (Fin 4))) = [] := by decide

-- The last element, the run before it, and one more element are dropped.
example : trimEnd [(0 : Fin 4), 1, 2, 2] = [0] := by decide

example : trimEnd [(0 : Fin 4), 1, 2, 3] = [0, 1] := by decide

example : trimEnd [(0 : Fin 4), 1, 2, 3, 3] = [0, 1] := by decide

example : trimEnd [(3 : Fin 4), 3, 3] = [] := by decide

example : trimEnd [(3 : Fin 4)] = [] := by decide

example : trimEnd ([] : List (Fin 4)) = [] := by decide

-- Entries are compared whole: `[1, 1]` is not equal to `[1]`.
example : trimEnd [[(0 : Fin 4)], [1], [1, 1]] = [[0]] := by decide

example : trimEnd [[(0 : Fin 4)], [2], [1], [1]] = [[0]] := by decide

/-! ### Alignments, covered positions and pileup entries -/

/-- A gapless alignment of the read `r` starting at assembly position `s`. -/
def gl (s : ℕ) (r : List (Fin 4)) : ReadAlignment (Fin 4) :=
  ⟨s, r.map fun b => (some b, some b)⟩

-- `G T A C G A` at `3`: covers `3, …, 8`, and trimming drops the entries at `7` and `8`.
example : (gl 3 [2, 3, 0, 1, 2, 0]).Covers 3 ∧ (gl 3 [2, 3, 0, 1, 2, 0]).Covers 8 := by decide

example : ¬(gl 3 [2, 3, 0, 1, 2, 0]).Covers 2 ∧ ¬(gl 3 [2, 3, 0, 1, 2, 0]).Covers 9 := by decide

example : (gl 3 [2, 3, 0, 1, 2, 0]).pileupEntry 3 = some [2] := by decide

example : (gl 3 [2, 3, 0, 1, 2, 0]).pileupEntry 6 = some [1] := by decide

example : (gl 3 [2, 3, 0, 1, 2, 0]).pileupEntry 7 = none := by decide

example : (gl 3 [2, 3, 0, 1, 2, 0]).pileupEntry 2 = none := by decide

-- An insertion column adds no covered position.
example : (ReadAlignment.mk 1 [((some 0 : Option (Fin 4)), some 0), (none, some 3),
    (some 1, some 1)]).Covers 2 ∧
    ¬(ReadAlignment.mk 1 [((some 0 : Option (Fin 4)), some 0), (none, some 3),
    (some 1, some 1)]).Covers 3 := by
  decide

/-! ### Fractional depth -/

/-- A read with two alignments that both cover position `2`. -/
def tandem : List (ReadAlignment (Fin 4)) := [gl 0 [0, 1, 0, 1, 2, 3], gl 2 [0, 1, 2, 3, 3, 2]]

example : readDepth tandem 2 = 1 := by decide +kernel

example : readDepth tandem 0 = 1 / 2 := by decide +kernel

example : readDepth tandem 5 = 1 / 2 := by decide +kernel

-- The second alignment covers `7`, but trimming drops its entry there: no depth.
example : readDepth tandem 7 = 0 := by decide +kernel

example : readDepth tandem 8 = 0 := by decide +kernel

/-! ### Uniquely aligned reads at position `2` -/

/-- `G T A C G A` at `0`: entry `A` at `2`. -/
def readA : List (ReadAlignment (Fin 4)) := [gl 0 [2, 3, 0, 1, 2, 0]]

/-- `T G C G A T` at `1`: entry `G` at `2`. -/
def readG : List (ReadAlignment (Fin 4)) := [gl 1 [3, 2, 1, 2, 0, 3]]

/-- `G T A A` at `0`: covers `2`, but trimming drops its entry there. -/
def readTrim : List (ReadAlignment (Fin 4)) := [gl 0 [2, 3, 0, 0]]

/-- Seven reads with `A`, one with `G` and one trimmed at `2`. -/
def uniq : List (List (ReadAlignment (Fin 4))) := List.replicate 7 readA ++ [readG, readTrim]

example : pileupList uniq 2 = List.replicate 7 [0] ++ [[2]] := by decide

example : pileup uniq 2 = [[0], [2]] := by decide

example : count uniq 2 [0] = 7 ∧ count uniq 2 [2] = 1 ∧ count uniq 2 [1] = 0 := by decide

-- The trimmed read adds no depth at `2`.
example : depth uniq 2 = 8 := by decide +kernel

-- At `4` only `readG` keeps an entry; at `6` it is trimmed too.
example : depth uniq 4 = 1 ∧ depth uniq 6 = 0 := by decide +kernel

-- The counts at `2` add up to the depth `8`.
example : ((pileup uniq 2).map fun ν => (count uniq 2 ν : ℚ)).sum = 8 := by decide +kernel

example : IsValid .default uniq 2 [0] ∧ ¬IsInvalid .default uniq 2 [0] := by decide +kernel

example : IsInvalid .default uniq 2 [2] ∧ ¬IsValid .default uniq 2 [2] := by decide +kernel

example : ChangesTo .default uniq 2 [1] [0] := by decide +kernel

example : ¬ChangesTo .default uniq 2 [1] [2] := by decide +kernel

-- The rule does not change a call to itself.
example : ¬ChangesTo .default uniq 2 [0] [0] := by decide +kernel

example : polishedCall .default uniq 2 [1] = [0] := by decide +kernel

example : polishedCall .default uniq 2 [0] = [0] := by decide +kernel

/-- Five reads with `A`: the count `5` equals `n_min`. -/
def low : List (List (ReadAlignment (Fin 4))) := List.replicate 5 readA

example : count low 2 [0] = 5 ∧ ¬IsValid .default low 2 [0] := by decide +kernel

example : polishedCall .default low 2 [1] = [1] := by decide +kernel

/-- Seven reads with `A` and three with `G`. -/
def mid : List (List (ReadAlignment (Fin 4))) := List.replicate 7 readA ++ List.replicate 3 readG

-- `G` lies between `φ_inv d = 2` and `max (φ_val d) n_min = 5` and blocks the change.
example : depth mid 2 = 10 ∧ IsValid .default mid 2 [0] := by decide +kernel

example : ¬IsValid .default mid 2 [2] ∧ ¬IsInvalid .default mid 2 [2] := by decide +kernel

example : polishedCall .default mid 2 [1] = [1] := by decide +kernel

-- The current call `G` is itself between the thresholds, so it is not invalid: no change.
example : polishedCall .default mid 2 [2] = [2] := by decide +kernel

-- With `φ_val = 1 / 5`, `φ_inv = 1 / 2` and `n_min = 1`, `G` is both valid and invalid: `A` is
-- not the only valid entry, so the call is kept.
example : IsValid ⟨1 / 5, 1 / 2, 1⟩ mid 2 [2] ∧ IsInvalid ⟨1 / 5, 1 / 2, 1⟩ mid 2 [2] := by
  decide +kernel

example : ¬ChangesTo ⟨1 / 5, 1 / 2, 1⟩ mid 2 [1] [0] := by decide +kernel

example : polishedCall ⟨1 / 5, 1 / 2, 1⟩ mid 2 [1] = [1] := by decide +kernel

/-- Eight reads with `A` and two with `G`: the count of `G` equals `φ_inv d = 2`. -/
def edge : List (List (ReadAlignment (Fin 4))) := List.replicate 8 readA ++ List.replicate 2 readG

example : ¬IsInvalid .default edge 2 [2] ∧ ¬IsValid .default edge 2 [2] := by decide +kernel

example : polishedCall .default edge 2 [1] = [1] := by decide +kernel

-- With `φ_inv = 1 / 4`, the count `2` of `G` is below `φ_inv d = 5 / 2`.
example : polishedCall ⟨1 / 2, 1 / 4, 5⟩ edge 2 [1] = [0] := by decide +kernel

/-- `G T T C G A` at `0`: entry `T` at `2`. -/
def readT : List (ReadAlignment (Fin 4)) := [gl 0 [2, 3, 3, 1, 2, 0]]

/-- `G T C C G A` at `0`: entry `C` at `2`. -/
def readC : List (ReadAlignment (Fin 4)) := [gl 0 [2, 3, 1, 1, 2, 0]]

/-- `G T - C G A` at `0`: the empty entry of a deletion at `2`. -/
def readDel : List (ReadAlignment (Fin 4)) :=
  [⟨0, [(some 2, some 2), (some 3, some 3), (some 0, none), (some 1, some 1), (some 2, some 2),
    (some 0, some 0)]⟩]

/-- Seven reads with `A`, two each with `G`, `T` and `C`, and one with a deletion at `2`:
`φ_val d = 7` exceeds `n_min`. -/
def high : List (List (ReadAlignment (Fin 4))) :=
  List.replicate 7 readA ++ List.replicate 2 readG ++ List.replicate 2 readT ++
    List.replicate 2 readC ++ [readDel]

example : depth high 2 = 14 ∧ count high 2 [0] = 7 := by decide +kernel

example : ¬IsValid .default high 2 [0] ∧ IsInvalid .default high 2 [2] ∧
    IsInvalid .default high 2 [] := by
  decide +kernel

example : polishedCall .default high 2 [1] = [1] := by decide +kernel

-- With `φ_val = 2 / 5`, the count `7` exceeds `φ_val d = 28 / 5`.
example : polishedCall ⟨2 / 5, 1 / 5, 5⟩ high 2 [1] = [0] := by decide +kernel

/-- Sixteen reads with `A`, five each with `G` and `T`, and four with `C`: `d = 30`,
`φ_val d = 15` and `φ_inv d = 6`. -/
def wide : List (List (ReadAlignment (Fin 4))) :=
  List.replicate 16 readA ++ List.replicate 5 readG ++ List.replicate 5 readT ++
    List.replicate 4 readC

example : depth wide 2 = 30 ∧ count wide 2 [0] = 16 ∧ count wide 2 [2] = 5 := by decide +kernel

example : IsValid .default wide 2 [0] ∧ IsInvalid .default wide 2 [2] := by decide +kernel

example : polishedCall .default wide 2 [1] = [0] := by decide +kernel

/-! ### Reads aligned to the copies of a repeat -/

/-- A read aligned to two identical copies, at `0` and at `10`: entry `A` at `2` and at `12`. -/
def repA : List (ReadAlignment (Fin 4)) := [gl 0 [2, 3, 0, 1, 2, 0], gl 10 [2, 3, 0, 1, 2, 0]]

/-- The same read with `G` at the third letter. -/
def repG : List (ReadAlignment (Fin 4)) := [gl 0 [2, 3, 2, 1, 2, 0], gl 10 [2, 3, 2, 1, 2, 0]]

/-- Six reads aligned to two identical copies. -/
def rep : List (List (ReadAlignment (Fin 4))) := List.replicate 6 repA

example : AlignsOnceToEach repA {2, 12} ∧ ¬AlignsOnceToEach repA {2, 3, 12} := by decide

example : ¬AlignsOnceToEach readA {2, 12} ∧ ¬AlignsOnceToEach tandem {2, 4} := by decide

example : readDepth repA 2 = 1 / 2 ∧ readDepth repA 12 = 1 / 2 := by decide +kernel

-- Both alignments are trimmed at `4` and at `14`: no entry and no depth there.
example : ¬AlignsOnceToEach repA {4, 14} ∧ readDepth repA 4 = 0 := by decide +kernel

-- Depth `6 / 2 = 3` at each copy, while each copy counts all six entries.
example : depth rep 2 = 3 ∧ depth rep 12 = 3 := by decide +kernel

example : count rep 2 [0] = 6 ∧ count rep 12 [0] = 6 := by decide

example : polishedCall .default rep 2 [1] = [0] ∧ polishedCall .default rep 12 [1] = [0] := by
  decide +kernel

/-- Six reads from each of two copies that differ at `2` and `12`. -/
def diff : List (List (ReadAlignment (Fin 4))) := List.replicate 6 repA ++ List.replicate 6 repG

-- Both entries count `6 > max 3 5`: two valid entries, no change.
example : depth diff 2 = 6 ∧ IsValid .default diff 2 [0] ∧ IsValid .default diff 2 [2] := by
  decide +kernel

example : polishedCall .default diff 2 [1] = [1] := by decide +kernel

/-! ### Polishing an assembly -/

/-- Six reads with an insertion of `T` after position `2` and a deletion at position `4`. -/
def indel : List (List (ReadAlignment (Fin 4))) :=
  List.replicate 6 [⟨0, [(some 2, some 2), (some 3, some 3), (some 0, some 0), (none, some 3),
    (some 1, some 1), (some 2, none), (some 0, some 0), (some 1, some 1), (some 3, some 3)]⟩]

example : pileup indel 2 = [[0, 3]] ∧ pileup indel 4 = [[]] ∧ pileup indel 6 = [] := by decide

-- `G T A C G A` becomes `G T A T C A`.
example : polish .default indel [2, 3, 0, 1, 2, 0] = [2, 3, 0, 3, 1, 0] := by decide +kernel

-- With five reads per position no count exceeds `n_min = 5`: the assembly is unchanged.
example : polish .default low [3, 3, 1, 3, 2] = [3, 3, 1, 3, 2] := by decide +kernel

-- `T T C T` becomes `G T A C`: positions `0`, `2` and `3` change, position `1` already agrees.
example : polish .default uniq [3, 3, 1, 3] = [2, 3, 0, 1] := by decide +kernel

end CSLibExtTest.Bioinformatics.Assembly.PileupPolishing
