/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.OneTerminalSubsequenceTomography
public meta import MathlibExt.Combinatorics.Words.OneTerminalSubsequenceTomography

open GapMoment
#guard moment [true,false,true,false,true] 1 == 3
#guard moment [true,false,true,false,true] 2 == 1
#guard spell (fun i => if i=1 then 2 else 1) 2 == [true,false,true,true,false,true]
example : ∀ w v : List Bool,
    (w.count false=2 ∧ ∀ j≤2,moment w j=moment [true,false,true,false,true] j) →
    (v.count false=2 ∧ ∀ j≤2,moment v j=moment [true,false,true,false,true] j) → w=v :=
  (recover 2 (moment [true,false,true,false,true])).2.2.2
