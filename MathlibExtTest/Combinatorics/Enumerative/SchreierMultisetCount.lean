/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierMultisetCount

/-! # Boundary tests for uncolored Schreier multisets -/

open MetaMathlibExt

-- The top value may be the only element, and a top below the threshold is not admissible.
example : schreierMultisetCount 2 3 3 = 1 ∧ schreierMultisetCount 2 3 2 = 0 := by
  decide +kernel

-- Equal copies are indistinguishable: the uncolored counts are four and seven.
example : schreierMultisetCount 2 1 4 = 4 ∧ schreierMultisetCount 2 1 5 = 7 := by
  decide +kernel
