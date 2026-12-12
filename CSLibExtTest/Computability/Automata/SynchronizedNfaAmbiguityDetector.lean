/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SynchronizedNfaAmbiguityDetector
public meta import CSLibExt.Computability.Automata.SynchronizedNfaAmbiguityDetector

open TwinRuns
private def m : NFA Unit Bool := ⟨fun _ _ => Set.univ,{false},{false}⟩
example : [(),()] ∈ (detector m false).accepts := by
  apply (detects ..).2
  exact ⟨[false,false],[true,false],by simp [valid,m],by simp [valid,m],by decide⟩
