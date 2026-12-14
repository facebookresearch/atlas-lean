/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.EfficientAdversary

open Cslib.Crypto.Framework Cslib.Crypto.Framework.EfficientAdversary Cslib.Turing
open Turing Cslib.Turing.RandomTapeTM MetaMathlibExt.BitstringEncoding

private def emit : RandomTapeTM 0 1 where
  start := 0
  transition _ _ _ := ⟨0, fun _ => (none, 0), some true, none⟩
  readOnly _ _ _ := rfl

example : bitDecode (input 3 [false]) = some ([true, true, true], [false]) :=
  decode_input 3 [false]

private lemma emit_halts (X : ℕ → Set (List Bool)) : HaltsBy emit X (fun _ => 1) := by
  intro n x r
  rw [run_eq_iterate]
  rfl

example (X : ℕ → Set (List Bool)) : IsEfficient emit X :=
  ⟨1, by simpa using emit_halts X⟩

example : ¬ HaltsBy emit (fun _ => Set.univ) (fun _ => 0) := by
  intro h
  have h0 := h 0 ⟨[], trivial⟩ (fun _ => false)
  rw [run_eq_iterate] at h0
  change some (0 : Fin 1) = none at h0
  cases h0

example (n : ℕ) (x : List Bool) : responseLaw emit n x 1 [true] = 1 := by
  rw [responseLaw_apply]
  have h (r : ℤ → Bool) : ((emit.run (input n x) r 1).output) = [true] := by
    rw [run_eq_iterate]
    rfl
  simp [h]

example (X : ℕ → Set (List Bool)) :
    IsUniformFamily X (fun n x => responseLaw emit n x.val 1) :=
  ⟨0, 1, emit, 1, by simpa using emit_halts X, by simp⟩

example (X : ℕ → Set (List Bool)) : UniformlySecure X (fun _ _ => 0) :=
  fun _ _ => negligibleAdv_zero
