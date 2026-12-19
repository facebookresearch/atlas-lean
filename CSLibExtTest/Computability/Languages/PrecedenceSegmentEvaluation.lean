/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.PrecedenceSegmentEvaluation
public meta import CSLibExt.Computability.Languages.PrecedenceSegmentEvaluation

import Mathlib.Algebra.Ring.Nat
open PrecedenceScan
#guard value (2:Nat) [.plus 3,.times 5] == 17
#guard value (2:Nat) [.times 3,.plus 5] == 11
#guard act (summary [.times (3:Nat),.plus 4,.times 5]) 7 2 == (13,20)
