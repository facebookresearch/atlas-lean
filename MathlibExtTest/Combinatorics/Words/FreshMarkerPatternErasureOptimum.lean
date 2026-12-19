/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.FreshMarkerPatternErasureOptimum
public meta import MathlibExt.Combinatorics.Words.FreshMarkerPatternErasureOptimum

open PatternErase
#guard windows [1,1,1] ({[1,1]} : Finset (List Nat)) == {(0,1),(1,2)}
#guard windows [true] ({[]} : Finset (List Bool)) == ∅
example : Hits (windows [1,1,1] ({[1,1]} : Finset (List Nat))) {1} := by
  unfold Hits; decide
example : ¬Hits (windows [1,1,1] ({[1,1]} : Finset (List Nat))) {0} := by
  unfold Hits; decide
