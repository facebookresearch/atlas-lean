/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ReversibleLagGcdObservability
public meta import CSLibExt.Computability.Automata.ReversibleLagGcdObservability

example : ∃ t : Nat,0<t ∧ t<12 ∧ 12 ∣ t*8 ∧ 12 ∣ t*6 := ⟨6,by decide⟩
