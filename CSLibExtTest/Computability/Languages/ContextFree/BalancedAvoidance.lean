/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.BalancedAvoidance
public meta import CSLibExt.Computability.Languages.ContextFree.BalancedAvoidance

open BalancedAvoidance
#guard monitor.eval [] == 0
#guard monitor.eval [false,true,true,false] == 7
#guard monitor.eval [true,true,false,false] == 7
#guard monitor.eval [true,true,false,true] == 2
#guard monitor.eval [false,true,false,true] == 2
#guard monitor.eval [true,true,true,false,false,true] == 7

-- Accepted language of the monitor (false is a, true is b): the empty word is rejected,
-- the unbalanced word a is accepted (equal counts come from the context-free operand),
-- ba and aabb are accepted, and interior or overlapping hits are rejected.
example : monitor.eval [] ∉ monitor.accept := by
  change ¬(_ ≠ 0 ∧ _ ≠ 7); decide
example : monitor.eval [false] ∈ monitor.accept := by
  change _ ≠ 0 ∧ _ ≠ 7; decide
example : monitor.eval [true,false] ∈ monitor.accept := by
  change _ ≠ 0 ∧ _ ≠ 7; decide
example : monitor.eval [false,false,true,true] ∈ monitor.accept := by
  change _ ≠ 0 ∧ _ ≠ 7; decide
example : monitor.eval [false,false,true,true,false,true] ∉ monitor.accept := by
  change ¬(_ ≠ 0 ∧ _ ≠ 7); decide
example : monitor.eval [true,true,true,false,false,false] ∉ monitor.accept := by
  change ¬(_ ≠ 0 ∧ _ ≠ 7); decide
example : monitor.eval [false,true,true,false,false,true] ∉ monitor.accept := by
  change ¬(_ ≠ 0 ∧ _ ≠ 7); decide
