/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ExtremalSetTheory.PathPairExtremizers
public meta import MathlibExt.Combinatorics.ExtremalSetTheory.PathPairExtremizers

open PairExtremizers
#guard pattern 4 2 == {0,2,5,7}
#guard pattern 4 0 == {1,3,5,7}
#guard pattern 0 0 == ∅
example : pattern 4 1 ≠ pattern 4 3 := fun h => (by decide : ¬1=3) ((sharp 4 1 (by decide)).2.2 3 (by decide) h)
