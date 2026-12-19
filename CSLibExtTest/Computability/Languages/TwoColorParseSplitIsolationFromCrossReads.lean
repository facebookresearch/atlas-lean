/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TwoColorParseSplitIsolationFromCrossReads
public meta import CSLibExt.Computability.Languages.TwoColorParseSplitIsolationFromCrossReads

import Mathlib.Tactic
open CrossSplit

example : bill ({({0,1} : Finset (Fin 4))}) (fun _ => 3) (fun _ => 2) (fun _ => -1) 0 3 = 4 := by
  norm_num [bill]

private def F : Finset (Finset (Fin 4)) := {{0,1},{2,3}}
private def val (a b : Fin 4) := bill F (fun _ => 3/2) (fun x => x.val) (fun y => -(y.val : ℚ)) a b
example : val 0 3 + val 2 1 - val 0 1 - val 2 3 = 6 := by
  decide +kernel
