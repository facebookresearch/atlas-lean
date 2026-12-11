/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.TruncatedCliqueMeet
public meta import MathlibExt.Complexity.TruncatedCliqueMeet

open CliqueMeet
private def L : Finset (Finset Nat) := {{0,1}}
private def R : Finset (Finset Nat) := {{1,2}}
#guard (truncated L R 2).card == 0
#guard (truncated L R 3).card == 1
#guard {0,1,2} ∈ truncated L R 3
example : holds (fun _ _ : Nat => False) {9} := by simp [holds]
