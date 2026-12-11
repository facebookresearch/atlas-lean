/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.MarkedPumpingConverse
public meta import CSLibExt.Computability.Languages.MarkedPumpingConverse

open MarkedPump

example : ([0,1,1,2,2] : List (Fin 3)) ∈ lang := ⟨1,2,2,rfl,Or.inr rfl⟩
example : ([1,1,2] : List (Fin 3)) ∈ lang := ⟨0,2,1,rfl,Or.inl rfl⟩
example : ([] : List (Fin 3)) ∈ lang := ⟨0,0,0,rfl,Or.inl rfl⟩
example : ∃ b v, [0,1,2] = b :: v ∧ ∀ i, List.replicate i b ++ v ∈ lang :=
  pump_first ⟨1,1,1,rfl,Or.inr rfl⟩ (by decide)
