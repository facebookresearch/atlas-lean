/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationMallowsOddIndexGap

/-!
# Tests for gaps between odd positions of admissible parity sequences

In an admissible sequence, two consecutive odd positions are never at distance three.
-/

namespace MathlibExtTest.NumberTheory.MallowsRepresentationMallowsOddIndexGap

open MetaMathlibExt

#print axioms mallowsOddIndex_gap

example (x : ℕ → MallowsParityLetter) (hx : x ∈ mallowsAdmissible) (i : ℕ) :
    mallowsOddIndex x (i + 1) ≠ mallowsOddIndex x i + 3 := by
  intro h
  have := (mallowsOddIndex_gap x hx i).mp (by omega)
  omega

end MathlibExtTest.NumberTheory.MallowsRepresentationMallowsOddIndexGap
