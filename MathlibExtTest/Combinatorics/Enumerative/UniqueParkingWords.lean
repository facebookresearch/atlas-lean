/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.UniqueParkingWords
import Mathlib.Data.Fin.VecNotation

open MetaMathlibExt

private def enc {m : ℕ} (f : Fin (m + 1) → Fin (m + 1)) (i : Fin m) : Ordering :=
  compare (f i.castSucc) (f i.succ)

-- A rise followed by a tie and its reversed comparison word are both uniquely realized.
example : ∃! f : Fin 3 → Fin 3, IsParkingFunction 3 f ∧ enc f = ![.lt, .eq] := by
  apply (unique_parkingFunction_statEnc_iff 3 _).mpr
  exact Or.inl ⟨1, by decide⟩

example : ∃! f : Fin 3 → Fin 3, IsParkingFunction 3 f ∧ enc f = ![.eq, .gt] := by
  apply (unique_parkingFunction_statEnc_iff 3 _).mpr
  exact Or.inr ⟨1, by decide⟩

-- Two different parking functions have the same peak; neither direction of the theorem
-- should be read as saying that arbitrary comparison words have unique preimages.
example : ∃ f g : Fin 3 → Fin 3, f ≠ g ∧ IsParkingFunction 3 f ∧ IsParkingFunction 3 g ∧
    enc f = ![.lt, .gt] ∧ enc g = ![.lt, .gt] := by
  exact ⟨![0, 1, 0], ![0, 2, 0], by decide⟩
