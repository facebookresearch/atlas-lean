/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.RecursiveParentSubtreeHistoryLaw
public meta import CSLibExt.Algorithms.Lean.Graph.RecursiveParentSubtreeHistoryLaw

open ParentUrn
#guard trace ({0} : Finset (Fin 2)) 2 (0,2,()) == [true,true]
#guard trace ({0} : Finset (Fin 2)) 2 (1,2,()) == [false,false]
private def T (v : List Bool) :=
  letI := domain 2 2
  (Finset.univ.filter (fun h : Hist 2 2 => trace ({0} : Finset (Fin 2)) 2 h=v)).card
#guard T [true,true] == 2
#guard T [false,true] == 1
#guard T [true,false] == 1
#guard T [false,false] == 2
