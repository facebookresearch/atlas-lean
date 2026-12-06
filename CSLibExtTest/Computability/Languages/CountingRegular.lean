/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.CountingRegular

open Cslib.Language
open scoped Computability ENat

-- This automaton accepts the even lengths, including the empty word.
private def evenDFA : DFA (Fin 1) Bool where
  start := true
  step b _ := !b
  accept := {true}

private def unaryEven : Language (Fin 1) := evenDFA.accepts
private def unitEven : Language Unit := List.map (fun _ => (0 : Fin 1)) ⁻¹' unaryEven

private def unaryAlphabet : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

private theorem even_regular : unaryEven.IsRegular := ⟨Bool, inferInstance, evenDFA, rfl⟩

-- The witness is chosen over Fin 1, although the source words are written over Unit.
example : IsCountingRegular unitEven := by
  refine ⟨1, unaryEven, even_regular, fun n => ?_⟩
  exact countAtLength_relabel unaryAlphabet unaryEven n

example : ([] : List Unit) ∈ unitEven := by
  change ([] : List (Fin 1)) ∈ evenDFA.accepts
  exact rfl

example : ([()] : List Unit) ∉ unitEven := by
  change ([0] : List (Fin 1)) ∉ evenDFA.accepts
  simp [DFA.mem_accepts, evenDFA]

example : ([(), ()] : List Unit) ∈ unitEven := by
  change ([0, 0] : List (Fin 1)) ∈ evenDFA.accepts
  exact rfl

-- Strong counting-regularity transports through a genuine length filter, not just by
-- forgetting the filter. The odd filter has a different count at length zero.
private def unaryOdd : Language (Fin 1) := unaryEvenᶜ

example : IsCountingRegular (unaryEven ⊓ unaryOdd) :=
  (isStronglyCountingRegular_of_isRegular even_regular) unaryOdd even_regular.compl

example : countAtLength unaryEven 0 = 1 := by
  have h : lengthFiber unaryEven 0 = {[]} := by
    ext w
    change (w ∈ unaryEven ∧ w.length = 0) ↔ w = []
    constructor
    · exact fun hw => List.length_eq_zero_iff.mp hw.2
    · rintro rfl
      exact ⟨rfl, rfl⟩
  change (lengthFiber unaryEven 0).encard = 1
  rw [h, Set.encard_singleton]

example : countAtLength (unaryEven ⊓ unaryOdd) 0 = 0 := by
  rw [show unaryEven ⊓ unaryOdd = ⊥ from inf_compl_eq_bot]
  change (lengthFiber (⊥ : Language (Fin 1)) 0).encard = 0
  have h : lengthFiber (⊥ : Language (Fin 1)) 0 = ∅ := by
    ext w
    change (False ∧ w.length = 0) ↔ False
    simp
  rw [h, Set.encard_empty]

-- A finite alphabet need not be inhabited: the witness may use zero letters.
private def noLetters : DFA (Fin 0) Unit where
  start := ()
  step _ a := a.elim0
  accept := Set.univ

example : IsStronglyCountingRegular noLetters.accepts :=
  isStronglyCountingRegular_of_isRegular ⟨Unit, inferInstance, noLetters, rfl⟩
