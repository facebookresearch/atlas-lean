/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.ConsequenceMonotone

/-!
# Tests for monotonicity of the immediate consequence operator

For the empty program every relation heads no rule, so `T_P` keeps exactly its argument; and
`T_P` applied to a smaller set of facts gives a smaller set.
-/

open Cslib.Databases.Datalog

namespace CSLibExtTest.Databases.Datalog.ConsequenceMonotoneTests

example (I : Set Fact) : Program.T [] (I ∪ ∅) = I ∪ Program.conseq [] (I ∪ ∅) :=
  (Program.T_monotone []).2.2 I ∅ (by simp [Program.IsIDB]) (by simp)

example (P : Program) (K K' : Set Fact) (h : K ⊆ K') : P.T K ⊆ P.T K' :=
  (Program.T_monotone P).1 h

end CSLibExtTest.Databases.Datalog.ConsequenceMonotoneTests
