/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Frontier
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Frontier

/-! Equal-price ties do not duplicate a permutation class or merge two different resident sets. -/

namespace Cslib.Algorithms.Lean.WeightedPaging.TestsFrontier
open Cslib.Algorithms.Lean.OfflineCaching

private def check : IO Unit := do
  let rows : List (Row ℕ ℕ) := [⟨[2,5],[],7⟩,⟨[5,2],[],2⟩,⟨[2,9],[],2⟩,⟨[2,5],[],2⟩]
  let result := compact rows
  unless result.length == 2 && result.all (·.cost == 2) &&
      result.any (fun r => r.cache.contains 9) && result.any (fun r => r.cache.contains 5) do
    throw (IO.userError "wrong state equivalence or retained cost")
#eval check

end Cslib.Algorithms.Lean.WeightedPaging.TestsFrontier
