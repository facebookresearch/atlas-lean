/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.RealGateTrace
public meta import MathlibExt.Complexity.RealGateTrace

import Mathlib.Tactic
open RealGate
#guard trace [.conj 0 1,.neg 0,.disj 0 2] [true,false] == [false,true,true]
example : ¬allows [1,0] (.conj 0 1) (1/2) := by norm_num [allows]
example : allows [1/2,1/2] (.conj 0 1) (1/4) := by norm_num [allows]
