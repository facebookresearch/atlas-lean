/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.EpsilonNA.SilentDispatchUnion

/-! # Nullable and nonnullable branches; entry must precede every old move -/

namespace CSLibExtTest.Dispatch

open SilentDispatch

private def nullable : εNFA Bool Unit := ⟨fun _ _ => ∅,Set.univ,Set.univ⟩
private def letter : εNFA Bool Bool where
  start := {false}
  accept := {true}
  step a c := {b | a = false ∧ c = some true ∧ b = true}

example : AtLength (build nullable letter) [] 1 ∧ ¬AtLength (build nullable letter) [] 0 := by
  constructor
  · apply ((union_spectrum _ _).1 _ _).mpr
    exact ⟨0,rfl,Or.inl ⟨(),trivial,(),trivial,[],.nil _,rfl,rfl⟩⟩
  · intro h; obtain ⟨k,hk,_⟩ := ((union_spectrum _ _).1 _ _).mp h; omega

example : AtLength (build nullable letter) [true] 2 := by
  apply ((union_spectrum _ _).1 _ _).mpr
  exact ⟨1,rfl,Or.inr ⟨false,rfl,true,rfl,[some true],
    .cons true _ _ _ _ ⟨rfl,rfl,rfl⟩ (.nil _),rfl,rfl⟩⟩

example : ¬(build nullable letter).IsPath none (some (.inr true)) [some true] := by
  rw [paths]; simp

end CSLibExtTest.Dispatch
