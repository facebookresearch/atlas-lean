/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Optimality

/-! Symmetry concerns the score rather than the chosen matching of equal words. -/

namespace Cslib.Algorithms.Lean.CommonPartition.TestsOptimality

example (a b : List ℕ) : (solve a b).map Prod.fst = (solve b a).map Prod.fst := score_symmetric ..

end Cslib.Algorithms.Lean.CommonPartition.TestsOptimality
