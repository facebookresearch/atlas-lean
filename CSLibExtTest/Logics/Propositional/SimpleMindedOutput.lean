/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.SimpleMindedOutput

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.InputOutput

private abbrev P := Proposition (WithBot Bool)
private abbrev a : P := .atom (some false)
private abbrev x : P := .atom (some true)

-- A generating pair yields its head from the matching input.
example : x ∈ simpleOutput ({(a, x)} : Set (P × P)) {a} := by
  intro v _ H
  exact H x ⟨a, fun _ _ h ↦ h a rfl, rfl⟩

-- Input is not itself necessarily output, even for a nonempty generating set.
example : a ∉ simpleOutput ({(a, x)} : Set (P × P)) {a} := by
  intro h
  let v : WithBot Bool → Bool := fun z ↦ z.getD false
  have hfalse := h v rfl (by
    rintro y ⟨b, _, hb⟩
    obtain rfl : y = x := congrArg Prod.snd (Set.mem_singleton_iff.mp hb)
    rfl)
  exact Bool.noConfusion hfalse

-- The empty conjunction provides the tautological output, without norms or inputs.
example : (⊤ : P) ∈ derivableOutput ∅ ∅ := ⟨[], by simp, .taut⟩
