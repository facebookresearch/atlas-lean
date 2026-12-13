/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover
import Mathlib.Data.List.Permutation
meta import Mathlib.Data.List.Permutation

/-! A strictly largest first set can be suboptimal, even with all weights and durations one. -/

namespace Cslib.Algorithms.Lean.MinSumSetCover.TestsSolve

private def F : ℕ → Finset ℕ | 0 => {0} | 1 => {1,2,3} | 2 => {1,2,4,5} | _ => {4,5,6}
private def check : IO Unit := do
  let U := Finset.range 7; let w := fun _ : ℕ => 1; let ids := [0,1,2,3]
  let some (k,q) := minimumSum F U w ids | throw (IO.userError "valid instance rejected")
  unless q.mergeSort == ids && k == 12 && objective F U w w q == some k do
    throw (IO.userError "wrong sum or permutation")
  -- Forcing ID 2 first costs at least 13, independently of how the other sets are ordered.
  for tail in [0,1,3].permutations' do
    unless (objective F U w w (2::tail)).getD 0 ≥ 13 do throw (IO.userError "greedy comparison")
  unless (minimumSum F (insert 8 U) w ids).isNone && (minimumSum F U w (0::ids)).isNone do
    throw (IO.userError "invalid input")
  let zeroWeight := minimumSum F (insert 8 U) (fun x => if x = 8 then 0 else 1) ids
  unless zeroWeight.map Prod.fst == some 12 do
    throw (IO.userError "uncovered zero-weight element")
#eval check

end Cslib.Algorithms.Lean.MinSumSetCover.TestsSolve
