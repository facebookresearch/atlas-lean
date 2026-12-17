/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.BinaryBCHParameters
import Mathlib.FieldTheory.Finite.GaloisField

open Cslib.CodingTheory Module

-- For the degree-four extension of the binary field the length is fifteen. With k=13,
-- the basic bound costs at most eight binary dimensions and guarantees distance three.
example : let F := GaloisField 2 4
    Nat.card Fˣ = 15 ∧ 7 ≤ finrank (ZMod 2) (BinaryBCH.code F 13) ∧
      (3 : ℕ∞) ≤ (BinaryBCH.code F 13).minDist := by
  intro F
  have hm : finrank (ZMod 2) F = 4 := GaloisField.finrank 2 (by decide)
  have hn : Nat.card Fˣ = 15 := by rw [BinaryBCH.length_eq, hm]; decide
  refine ⟨hn, ?_, ?_⟩
  · have hd := BinaryBCH.le_finrank_code F 13 (by omega)
    simpa only [hn, hm] using hd
  · have hd := BinaryBCH.le_minDist_code F 13
    norm_num [hn] at hd
    exact hd

-- At k=n no parity constraints remain over either field.
example (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    BinaryBCH.code F (Nat.card Fˣ) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  simpa using BinaryBCH.le_finrank_code F (Nat.card Fˣ) le_rfl
