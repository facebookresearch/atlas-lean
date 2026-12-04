/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.MaximallySpanningSeeds

/-!
# Tests for maximally spanning seeds and binary seeding

The examples use natural numbers as characters. The query `qB = [20, 21, …, 29]` and the reference
`rB = [22, 23, 24, 25, 30, 31, 23, 24, 25, 26, 27, 32, 22, 23, 24, 25]` give, at the position
`5`, the backward-then-forward interval `[2, 6)` with the two reference offsets `0` and `12`, and
the forward-then-backward interval `[3, 8)` with the reference offset `6`; the characters `20`,
`21`, `28` and `29` do not occur in `rB`. The query `qC = [41, 41, 47, 47, 41, 47, 47, 47]` and the
reference `rC = [47, 47, 47, 41, 47, 41, 47, 47]` exercise binary seeding over several levels of
recursion. The query `qD = [41, 43, 41, 47, 47, 47, 41]` and the reference
`rD = [47, 47, 43, 47, 41, 41, 43, 41]` give, at the position `4`, two different extension
intervals `[3, 5)` and `[4, 6)`, and binary seeding of `qD` does not return the seed `(4, 0, 2)`
that the procedure returns at the position `4`.
Every example is checked by `decide` or `decide +kernel`, except one that applies
`isFullyCovering_binarySeeding`.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Alignment.MaximallySpanningSeeds

open Cslib.Bioinformatics.Alignment.MaximallySpanningSeeds

/-- The query `20, 21, …, 29`. -/
def qB : List ℕ := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]

/-- A reference with two occurrences of `22 23 24 25` and one of `23 24 25 26 27`. -/
def rB : List ℕ := [22, 23, 24, 25, 30, 31, 23, 24, 25, 26, 27, 32, 22, 23, 24, 25]

/-- A query whose characters all occur in `rC`. -/
def qC : List ℕ := [41, 41, 47, 47, 41, 47, 47, 47]

/-- The reference for `qC`. -/
def rC : List ℕ := [47, 47, 47, 41, 47, 41, 47, 47]

/-- A query whose odd length `7` makes the two rounded midpoints `3` and `4` differ. -/
def qD : List ℕ := [41, 43, 41, 47, 47, 47, 41]

/-- The reference for `qD`. -/
def rD : List ℕ := [47, 47, 43, 47, 41, 41, 43, 41]

/-! ### Seeds and coverage -/

example : IsSeed qB rB ⟨2, 12, 4⟩ := by decide

example : IsSeed qB rB ⟨3, 6, 5⟩ := by decide

/-- A triple of length `0` is no seed, although its empty window matches `rB` at `7`. -/
example : ¬ IsSeed qB rB ⟨3, 7, 0⟩ := by decide

/-- The window `[1, 3)` of the two-letter query `22 23` is cut to `23`, which matches `rB` at `1`,
but `1 + 2` exceeds the query length. -/
example : ¬ IsSeed [22, 23] rB ⟨1, 1, 2⟩ := by decide

example : ¬ IsSeed qB rB ⟨2, 1, 4⟩ := by decide

/-- The window `22 23 24 25` does not fit into `rB` from the offset `14`. -/
example : ¬ IsSeed qB rB ⟨2, 14, 4⟩ := by decide

example : Seed.Covers ⟨3, 6, 5⟩ 3 ∧ Seed.Covers ⟨3, 6, 5⟩ 7 := by decide

example : ¬ Seed.Covers ⟨3, 6, 5⟩ 2 ∧ ¬ Seed.Covers ⟨3, 6, 5⟩ 8 := by decide

/-- The seeds of the query `41 43` and the reference `43 41 43`. -/
example : seeds [41, 43] [43, 41, 43] = {⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 2, 1⟩, ⟨0, 1, 2⟩} := by
  decide

example : IsFullyCovering qB ({⟨0, 0, 4⟩, ⟨4, 0, 6⟩} : Finset Seed) := by decide

/-- The query position `9` is not covered. -/
example : ¬ IsFullyCovering qB ({⟨0, 0, 4⟩, ⟨4, 0, 5⟩} : Finset Seed) := by decide

/-! ### Non-enclosure and the outmost query positions -/

example : IsNonEnclosed {⟨2, 0, 4⟩, ⟨2, 12, 4⟩, ⟨3, 6, 5⟩} ⟨3, 6, 5⟩ := by decide

/-- A triple is not enclosed by itself. -/
example : IsNonEnclosed {⟨3, 6, 5⟩} ⟨3, 6, 5⟩ := by decide

example : ¬ IsNonEnclosed {⟨2, 0, 4⟩} ⟨3, 0, 2⟩ := by decide

/-- Another triple over the same query interval encloses. -/
example : ¬ IsNonEnclosed {⟨2, 0, 4⟩, ⟨2, 12, 4⟩} ⟨2, 0, 4⟩ := by decide

/-- A triple of length `0` is enclosed by nothing. -/
example : IsNonEnclosed {⟨2, 0, 4⟩} ⟨5, 0, 0⟩ := by decide

example : IsNonEnclosed {⟨3, 0, 3⟩} ⟨2, 0, 4⟩ := by decide

example : IsNonEnclosed {⟨2, 0, 3⟩} ⟨2, 0, 4⟩ := by decide

example : seedsBegin {⟨3, 6, 5⟩, ⟨2, 12, 4⟩} = 2 := by decide

example : seedsEnd {⟨2, 12, 4⟩, ⟨3, 6, 5⟩} = 8 := by decide

example : seedsBegin ∅ = 0 ∧ seedsEnd ∅ = 0 := by decide

/-! ### Index operations and maximal extensions -/

example : startOccurrences qB rB 5 = [3, 8, 15] := by decide

/-- The character `20` does not occur in `rB`, and there is no position `10` in `qB`. -/
example : startOccurrences qB rB 0 = [] ∧ startOccurrences qB rB 10 = [] := by decide

example : extendBackward rB 24 [3, 8, 15] = [2, 7, 14] := by decide

/-- The offset `0` has no character on its left. -/
example : extendBackward rB 22 [0, 13] = [12] := by decide

example : extendForward rB 26 1 [3, 8, 15] = [8] := by decide

example : maxBackward qB rB 5 [3, 8, 15] = (2, [0, 12]) := by decide

example : maxBackward qB rB 0 [7] = (0, [7]) := by decide

/-- There is no position `11` in `qB`, so nothing is extended. -/
example : maxBackward qB rB 12 [3] = (12, [3]) := by decide

example : extendForwardWhile rB 5 [26, 27, 28] 6 [3, 8, 15] = (8, [8]) := by decide

example : maxForward qB rB 5 6 [3, 8, 15] = (8, [8]) := by decide

example : maxForward qB rB 2 6 [0, 12] = (6, [0, 12]) := by decide

example : backwardForward qB rB 5 = (2, 6, [0, 12]) := by decide

example : forwardBackward qB rB 5 = (3, 8, [6]) := by decide

/-- At a position whose character does not occur, both orders return the one-position interval. -/
example : backwardForward qB rB 0 = (0, 1, []) ∧ forwardBackward qB rB 0 = (0, 1, []) := by
  decide

/-- The forward phase after the backward phase measures the pattern from the start `3`. -/
example : backwardForward qD rD 4 = (3, 5, [0]) ∧ forwardBackward qD rD 4 = (4, 6, [0]) := by
  decide

/-- At the position `5` the forward phase reaches the last character `41` of `qD`. -/
example : forwardBackward qD rD 5 = (5, 7, [3]) := by decide

example : seedsOf 3 8 [6, 9] = {⟨3, 6, 5⟩, ⟨3, 9, 5⟩} := by decide

/-! ### Maximally spanning seeds -/

example : maximallySpanning qB rB 5 = {⟨2, 0, 4⟩, ⟨2, 12, 4⟩, ⟨3, 6, 5⟩} := by decide

example : maximallySpanning qB rB 0 = ∅ := by decide

example : maximallySpanningSpan qB rB 5 = (2, 8) := by decide

example : maximallySpanning qD rD 4 = {⟨3, 0, 2⟩, ⟨4, 0, 2⟩} ∧
    maximallySpanningSpan qD rD 4 = (3, 6) := by
  decide

/-- The seed `(0, 5, 3)` of `qD` and `rD` starts before `3` but does not cover `4`. -/
example : IsMaximallySpanning qD rD 4 {⟨3, 0, 2⟩, ⟨4, 0, 2⟩} := by decide +kernel

example : IsMaximallySpanning qB rB 5 {⟨2, 0, 4⟩, ⟨2, 12, 4⟩, ⟨3, 6, 5⟩} := by decide +kernel

/-- Without the forward-then-backward seed, the seed `(3, 6, 5)` ends after the end `6`. -/
example : ¬ IsMaximallySpanning qB rB 5 {⟨2, 0, 4⟩, ⟨2, 12, 4⟩} := by decide +kernel

/-- Without the backward-then-forward seeds, the seed `(2, 0, 4)` starts before the start `3`. -/
example : ¬ IsMaximallySpanning qB rB 5 {⟨3, 6, 5⟩} := by decide +kernel

/-- The seed `(6, 9, 2)` does not cover the position `5`. -/
example : ¬ IsMaximallySpanning qB rB 5 {⟨2, 0, 4⟩, ⟨2, 12, 4⟩, ⟨3, 6, 5⟩, ⟨6, 9, 2⟩} := by
  decide +kernel

/-- The seed `(2, 0, 3)` starts before the position `5` and ends at `5`, so it does not cover it. -/
example : ¬ IsMaximallySpanning qB rB 5 {⟨2, 0, 4⟩, ⟨2, 12, 4⟩, ⟨3, 6, 5⟩, ⟨2, 0, 3⟩} := by
  decide +kernel

/-! ### Binary seeding -/

unseal binarySeeding in
example : binarySeeding qC rC 0 8 =
    {⟨0, 3, 1⟩, ⟨0, 5, 1⟩, ⟨1, 5, 3⟩, ⟨2, 1, 4⟩, ⟨3, 4, 4⟩, ⟨5, 0, 3⟩} := by
  decide +kernel

unseal binarySeeding in
example : binarySeeding qC rC 5 3 = ∅ := by
  decide +kernel

unseal binarySeeding in
/-- Binary seeding of `[0, 7)` runs the procedure at the positions `3`, `1` and `6` only, so the
seed `(4, 0, 2)`, which the procedure returns at the positions `4` and `5`, is not in the result. -/
example : binarySeeding qD rD 0 7 = {⟨0, 5, 3⟩, ⟨3, 0, 2⟩, ⟨5, 3, 2⟩} := by
  decide +kernel

example : IsFullyCovering qC (binarySeeding qC rC 0 qC.length) :=
  isFullyCovering_binarySeeding (by decide)

example : BinarySeedingCall qB rB (0, 2) (0, 10) ∧ BinarySeedingCall qB rB (8, 10) (0, 10) := by
  decide

example : ¬ BinarySeedingCall qB rB (0, 3) (0, 10) ∧ ¬ BinarySeedingCall qB rB (2, 8) (0, 10) := by
  decide

/-- From `[0, 7)` binary seeding runs the procedure at `3`, whose span is `(3, 5)`, not at `4`. -/
example : BinarySeedingCall qD rD (5, 7) (0, 7) ∧ ¬ BinarySeedingCall qD rD (6, 7) (0, 7) := by
  decide

/-- From `[4, 7)` binary seeding runs the procedure at `5`, whose span is `(4, 7)`, not at `6`. -/
example : BinarySeedingCall qD rD (4, 4) (4, 7) ∧ ¬ BinarySeedingCall qD rD (4, 5) (4, 7) := by
  decide

/-- The interval `[5, 5)` is empty, so binary seeding calls nothing from it. -/
example : ¬ BinarySeedingCall qB rB (5, 2) (5, 5) := by decide

end CSLibExtTest.Bioinformatics.Alignment.MaximallySpanningSeeds
