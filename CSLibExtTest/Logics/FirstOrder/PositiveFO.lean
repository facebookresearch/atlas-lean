/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PositiveFO

open Cslib.Logic.PositiveFO

namespace PositiveFOTest

-- Raising the second letter keeps the length, so `[1, 2] ≤ [1, 3]` letter by letter.
example : wordLe [1, 2] [(1 : ℕ), 3] := ⟨rfl, by decide⟩

-- Words of different lengths are incomparable.
example : ¬ wordLe [(1 : ℕ)] [1, 2] := fun ⟨h, _⟩ => by simp at h

example : (3 : ℕ) ∈ upLetter 2 := show (2 : ℕ) ≤ 3 by decide

-- `∃ x. ↑2(x)` holds in `[1, 3]`, witnessed by the second position.
example : (FOPlus.ex (FOPlus.up (2 : ℕ) 0)).Realize [1, 3] Fin.elim0 :=
  ⟨1, show (2 : ℕ) ≤ 3 by decide⟩

-- The full language is monotone.
example : IsMonotone (Set.univ : Language ℕ) := fun _ _ _ _ => trivial

end PositiveFOTest
