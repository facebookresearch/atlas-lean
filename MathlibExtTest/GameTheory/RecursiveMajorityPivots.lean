/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RecursiveMajorityPivots
import Mathlib.Tactic

/-! # Pivots for unanimous and split votes, and the two-level joint law -/

open MathlibExt.GameTheory.RecursivePivots Finset

namespace MathlibExtTest.GameTheory.RecursiveMajorityPivots

-- The minority child is not pivotal. Either of the two majority children is.
example : pivotalCount 0 true = 1 ∧ pivotalCount 1 (true,true,true) = 0 ∧
    pivotalCount 1 (true,false,true) = 2 ∧
    root 1 (flip 1 (true,false,true) (.inr (.inl ()))) = true ∧
    root 1 (flip 1 (true,false,true) (.inl ())) = false := by decide

-- Zero, two, or four leaves can be pivotal at height two. These are the exact
-- generating-polynomial coefficients, not just the first moment.
example (z : ℝ) : pivotalPGF 2 z = (19 + 18*z^2 + 27*z^4)/64 := by
  rw [(pivotal_count_recursion 1 z true).2.1, (pivotal_count_recursion 0 z false).2.1,
    (pivotal_count_recursion 0 z true).1]; ring

-- Directly count each root-sign half of the zero-pivot class at height two.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
example : ((univ : Finset (Board 2)).filter (fun x => pivotalCount 2 x = 0 ∧ root 2 x)).card = 76 ∧
    ((univ : Finset (Board 2)).filter (fun x => pivotalCount 2 x = 0 ∧ root 2 x = false)).card = 76 := by
  decide

end MathlibExtTest.GameTheory.RecursiveMajorityPivots
