/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.RowDiffSinkBasins
meta import CSLibExt.Bioinformatics.Assembly.RowDiffSinkBasins

/-! # Executable fixtures for the RowDiff backward anchor pass -/

namespace CSLibExtTest.Bioinformatics.Assembly.RowDiffSinkBasins

open Cslib.Bioinformatics.Assembly.RowDiff.SinkBasins

-- Basins rooted at 0 and 6, plus a self-loop and a cycle with an incoming branch.
private def succ : Fin 14 → Option (Fin 14) :=
  ![none, some 0, some 1, some 1, some 3, some 4, none, some 6, some 8, some 10,
    some 13, some 9, some 5, some 9]

private def cropped : Input 14 := ofSuccessor succ

private def augmented : Input 14 where
  succ := cropped.succ
  incoming := { cropped.incoming with
    adjacency := fun w =>
      cropped.incoming.adjacency w ++ (if w = 0 then [1, 8] else if w = 6 then [9, 11] else []) }
  complete := fun h => List.mem_append.mpr (Or.inl (cropped.complete h))

private def mask {n : ℕ} (g : Input n) (M : ℕ) : List Bool :=
  (anchors g M).toArray.toList

-- Candidate links from 8, 9 and 11 are not selected successors of those vertices.
-- The duplicate selected link from 1 still appears in the filtered index but not the frontier.
#guard predecessors augmented 0 == [1, 1]
#guard predecessors augmented 6 == [7]
#guard frontier augmented 0 == [0, 6]
#guard frontier augmented 1 == [1, 7]
#guard frontier augmented 2 == [2, 3]
#guard frontier augmented 3 == [4]
#guard frontier augmented 4 == [5]
#guard frontier augmented 5 == [12]
#guard frontier augmented 6 == []
#guard (distances augmented).toArray ==
  #[some 0, some 1, some 2, some 2, some 3, some 4, some 0, some 1, none, none, none, none,
    some 5, none]
#guard (distances augmented).toArray == (distances cropped).toArray

#guard mask augmented 1 ==
  [true, true, true, true, true, true, true, true, false, false, false, false, true, false]
#guard mask augmented 2 ==
  [true, false, true, true, false, true, true, false, false, false, false, false, false, false]
#guard mask augmented 3 ==
  [true, false, false, false, true, false, true, false, false, false, false, false, false, false]
#guard mask augmented 20 ==
  [true, false, false, false, false, false, true, false, false, false, false, false, false, false]

private def chain : Input 5 := ofSuccessor ![some 1, some 2, some 3, some 4, none]

-- The greatest possible finite sink distance on this graph is the last painted layer.
#guard (distances chain).toArray == #[some 4, some 3, some 2, some 1, some 0]
#guard mask chain 4 == [true, false, false, false, true]
#guard (distances (ofSuccessor (n := 1) (fun _ => none))).toArray == #[some 0]
#guard (distances (ofSuccessor (n := 1) some)).toArray == #[none]
#guard (distances (ofSuccessor (n := 0) Fin.elim0)).toArray == #[]

end CSLibExtTest.Bioinformatics.Assembly.RowDiffSinkBasins
