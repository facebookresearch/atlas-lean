/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.BoostedSuccessorRowCalibration
public meta import CSLibExt.Computability.Automata.BoostedSuccessorRowCalibration

import Mathlib.Tactic
open BoostRow
example : score (fun _ : Unit => true) (fun _ => (1:ℚ)) (fun j => if j then 3 else 4)
    (fun _ => 2) () true=6 := by norm_num [score]
