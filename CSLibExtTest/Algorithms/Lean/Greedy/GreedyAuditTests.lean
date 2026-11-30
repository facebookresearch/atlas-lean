/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.GreedyAudit
public meta import CSLibExt.Algorithms.Lean.Greedy.GreedyAudit

/-!
# Tests for the index of greedy optimality theorems

Checks for the greedy audit adapters.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.GreedyAuditTests

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Cslib.Algorithms.Lean.GraphicMatroid
  Cslib.Algorithms.Lean.OfflineCaching

universe u v

#check @Cslib.Algorithms.Lean.TimeM.matroidGreedy_isBase_sum_le
#check @Cslib.Algorithms.Lean.huffman_pathCode_optimal

end Cslib.Algorithms.Lean.GreedyAuditTests
