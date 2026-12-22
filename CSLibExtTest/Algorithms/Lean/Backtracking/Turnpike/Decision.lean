/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Decision

/-! Saturation recovers equality; without saturation the existing predicate is weaker. -/

namespace Cslib.Algorithms.Lean.Turnpike.TestsDecision

example : (reconstruct 3 ([1,2,3] : List ℕ)).Nonempty ↔
    MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset.PartialDigestSupersetFeasible
      ([1,2,3],3) := full_count_iff 3 [1,2,3] rfl
example : reconstruct 3 ([1] : List ℕ) = ∅ := sparse_separation.2

end Cslib.Algorithms.Lean.Turnpike.TestsDecision
