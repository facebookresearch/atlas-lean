/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Alignment.FOGSAA
meta import CSLibExt.Bioinformatics.Alignment.FOGSAA

/-! # Executable boundary and pruning controls for exact branch-and-bound alignment -/

namespace Cslib.Bioinformatics.Alignment.FOGSAATest

open Cslib.Algorithms.Lean FOGSAA

private def ordinary : Scores := ⟨1, -1, -2⟩
private def costlyMismatch : Scores := ⟨3, -4, -1⟩
private def tied : Scores := ⟨1, -2, -1⟩

-- Empty and one-sided inputs retain genuine columns, not just a gap score.
#guard align ordinary ([] : List Nat) [] == []
#guard align ordinary [1, 2] [] == [(some 1, none), (some 2, none)]
#guard align ordinary [] [1, 2] == [(none, some 1), (none, some 2)]

-- All three orderings of mismatch versus two gaps, including retaining the tying incumbent.
#guard align ordinary [0] [1] == [(some 0, some 1)]
#guard align tied [0] [1] == [(some 0, some 1)]
#guard score costlyMismatch (align costlyMismatch [0] [1]) == -2
#guard score costlyMismatch (seed [0] [1]) == -4

-- Check both projections and the no-double-gap condition on an improved, nontrivial path.
private def witness := align costlyMismatch [0, 1, 0] [1, 0, 1]
#guard witness.filterMap Prod.fst == [0, 1, 0]
#guard witness.filterMap Prod.snd == [1, 0, 1]
#guard witness.all (· != (none, none))
#guard score costlyMismatch witness == 4

-- A match and a gap shrinking the difference can tie. Widening a gap changes both estimates;
-- its lower estimate increases in the costly-mismatch regime.
#guard fitness ordinary 0 8 6 == (2, -10)
#guard fitness ordinary 1 7 5 == (2, -8)
#guard fitness ordinary (-2) 7 6 == (2, -10)
#guard fitness ordinary (-2) 6 7 == (2, -10)
#guard fitness costlyMismatch (-1) 0 1 == (-2, -2)
#guard fitness costlyMismatch 0 1 1 == (3, -4)

-- Histories that consume the same two letters can have different negative present scores.
private def diagonal : Node Nat := ⟨[(some 0, some 1)], [2], [3]⟩
private def gaps : Node Nat := ⟨[(some 0, none), (none, some 1)], [2], [3]⟩
#guard beats ordinary diagonal gaps && !beats ordinary gaps diagonal
#guard !beats ordinary gaps gaps && !beats ordinary diagonal { gaps with left := [] }
#guard (rank ordinary [gaps, diagonal]).map (Node.upper ordinary) == [0, -3]
#guard diagonal.children.length == 3

-- The lower limit does not constrain every path. Dropping 2G ≤ M breaks the upper bound.
#guard score ordinary gaps.prefix < future ordinary.mismatch ordinary.gap 1 1
#guard (alignments [0] [0]).all fun w =>
  score ordinary w != future ordinary.mismatch ordinary.gap 1 1
#guard (alignments [0] [1]).all fun w =>
  score ordinary w < future ordinary.matchScore ordinary.gap 1 1
private def invalid : Scores := ⟨-3, -4, -1⟩
#guard score invalid ([(some 0, none), (none, some 0)] : Alignment Nat) >
  future invalid.matchScore invalid.gap 1 1

-- Each condition on the match score is needed for a guarantee across all inputs. These
-- compare the returned alignment's score with the independent table, not just the estimates.
#guard (score invalid (align invalid [0] [0]), NeedlemanWunsch.nwTab invalid.subst invalid.gap
    [0] [0]) == (-3, -2)
#guard
  let s : Scores := ⟨0, 3, 0⟩
  let xs := [0, 1]
  (score s (align s xs xs), NeedlemanWunsch.nwTab s.subst s.gap xs xs) == (0, 3)

end Cslib.Bioinformatics.Alignment.FOGSAATest
