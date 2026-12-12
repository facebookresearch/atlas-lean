/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.LocalRecovery

open Cslib.CodingTheory

-- In the length-two repetition code the other symbol always repairs the erased one.
example (F : Type*) : ∀ i : Fin 2,
    LocallyRecoverableAt (Set.range (fun (a : F) (_ : Fin 2) ↦ a)) 1 i := by
  intro i
  refine ⟨{1 - i}, ?_, by simp, ?_⟩
  · fin_cases i <;> decide
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    exact h _ (Finset.mem_singleton_self _)

-- Avoid truncated natural subtraction: at k=5, r=2 the redundancy term is three.
example {F : Type*} [Field F] [Finite F] [DecidableEq F] {n d : ℕ}
    {C : LinearCode F (Fin n)} (h : C.IsLocallyRecoverable 2 d) (hk : Module.finrank F C = 5) :
    d + 8 ≤ n + 2 := by
  have hh := h.singleton_bound (hk ▸ (by decide : 0 < 5)) (by decide)
  rw [hk] at hh
  exact hh
