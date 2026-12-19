/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.FewestSettlementTransfers.Partition
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.FewestSettlementTransfers.Partition

/-! Distinct account labels with equal balances; two optimal pairings. -/

namespace Cslib.Algorithms.Lean.FewestSettlementTransfers.PartitionTests

open Finset

private def b (x : Fin 4) : ℤ := if x < 2 then -1 else 1
private def crossed : List (Finset (Fin 4)) := [{0,3},{1,2}]

private theorem ok : Balanced b univ crossed := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ = ∅
  decide

example : 2 ≤ (maxBlocks b univ).length :=
  (maxBlocks_spec b univ (by decide)).2 crossed ok

private def check : IO Unit := do
  let p := maxBlocks b univ
  unless p.length == 2 && p.all (fun a => a.card == 2 && (∑ x ∈ a, b x) == 0) do
    throw (IO.userError "four distinct labels give two zero-sum pairs")
  unless (maxBlocks b ∅).isEmpty do throw (IO.userError "empty partition")

#eval check

end Cslib.Algorithms.Lean.FewestSettlementTransfers.PartitionTests
