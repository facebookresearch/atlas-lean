/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FiveVoteReduction
public meta import MathlibExt.Complexity.FiveVoteReduction

import Mathlib.Tactic
open FiveVote
example : win (2/3) = 64/81 := by norm_num [win,mass]
example : win 1 = 1 := by norm_num [win,mass]
example : win (1/2) = 1/2 := by norm_num [win,mass]
