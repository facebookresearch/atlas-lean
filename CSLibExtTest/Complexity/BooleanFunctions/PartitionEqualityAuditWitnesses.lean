/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PartitionEqualityAuditWitnesses
public meta import CSLibExt.Complexity.BooleanFunctions.PartitionEqualityAuditWitnesses

open BlockAudit
private abbrev parity := Setoid.ker (fun i : Nat => i%2)
example : Witness parity 0 1 (3,4) := Or.inr ⟨rfl,rfl⟩
example : ¬Witness parity 0 1 (2,4) := by
  change ¬((0%2=2%2 ∧ 1%2=4%2) ∨ (1%2=2%2 ∧ 0%2=4%2)); decide
