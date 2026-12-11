/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.StringEdgeSubdivision
public meta import CSLibExt.Computability.Automata.StringEdgeSubdivision

open StringEdge
private def edges : List (Nat × List Bool × Nat) := [(0,[],1),(1,[true,false],2)]
#guard (inventory edges).length == 4
example : Run edges (.inl 0) [true,false] 2 := (subdivision edges).1 _ _ _ |>.2
  (.edge (q := 1) (l := []) (by decide) (.edge (l := [true,false]) (by decide) (.stay 2)))
