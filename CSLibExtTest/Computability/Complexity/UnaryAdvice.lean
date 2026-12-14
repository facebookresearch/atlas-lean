/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.UnaryAdvice

open Cslib.Complexity.Classes

-- Unary languages may contain the empty string without containing any positive-length input.
example : (fun x : List Bool => x.isEmpty) ∈ PPoly := by
  apply mem_ppoly_of_unary
  intro x hx
  cases x <;> simp_all

-- The undecidable language still rejects every word that contains a zero.
example : ∃ L ∈ PPoly, (∀ x : List Bool, false ∈ x → L x = false) ∧
    ¬ComputablePred (fun x => L x = true) := by
  obtain ⟨L, hu, hp, hn⟩ := exists_undecidable_unary_mem_ppoly
  refine ⟨L, hp, ?_, hn⟩
  intro x hx
  cases h : L x with
  | false => rfl
  | true => simpa using (List.eq_replicate_iff.mp (hu x h)).2 false hx
