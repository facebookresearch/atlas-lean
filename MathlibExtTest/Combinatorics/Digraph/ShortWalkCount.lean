/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.ShortWalkCount

/-! A parallel pair contributes two one-edge paths, but only one empty path at the sink. -/

private def parallelPair : Matrix (Fin 2) (Fin 2) ℕ :=
  fun u v => if u = 0 ∧ v = 1 then 2 else 0

example : parallelPair.shortWalkCount 0 1 = 2 := by decide
example : parallelPair.shortWalkCount 1 1 = 1 := by decide
example : parallelPair.shortWalkCount 1 0 = 0 := by decide
