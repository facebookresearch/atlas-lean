/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.OrderedColumnQuantization
public meta import MathlibExt.Complexity.OrderedColumnQuantization

open ColumnQuant
private def f (i : Nat) : ℚ := if i = 0 then 0 else if i ≤ 2 then 1/3 else 1
#guard (List.range 3).map (cell 3 f) == [2,0,6]
#guard (List.range 3).map (cell 0 f) == [0,0,1]
