/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.SingleRotationParseMarginalOrientations
public meta import CSLibExt.Computability.Languages.SingleRotationParseMarginalOrientations

import Mathlib.Tactic
open RotationDeck Finset

example : crosses (0, 2) (1, 3) := by unfold crosses; decide
example : ¬ crosses (0, 2) (0, 3) := by unfold crosses; decide
example : crosses (1, 3) (2, 4) := by unfold crosses; decide
example : reading ({0, 2} : Finset (Fin 4)) (fun i => if i = 0 then 1 else 3)
    (fun i => if i = 0 then 1/3 else 2/3) 1 = 1/3 := by norm_num [reading]
