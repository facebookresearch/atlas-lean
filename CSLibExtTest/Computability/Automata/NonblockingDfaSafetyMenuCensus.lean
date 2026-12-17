/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.NonblockingDfaSafetyMenuCensus
public meta import CSLibExt.Computability.Automata.NonblockingDfaSafetyMenuCensus

open SafeMenu Finset
private def switchD : DFA Bool Bool := ⟨fun _ a => a,false,∅⟩
example : prune switchD (fun _ => {true}) {false}=∅ := by decide
example : prune switchD (fun _ => ∅) {false}={false} := by decide
example : allowed switchD {true} false={true} := by decide
