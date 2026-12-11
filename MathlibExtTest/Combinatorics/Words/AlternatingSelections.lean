/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Words.AlternatingSelections

/-! # The shortest fences and the middle transition on a six-arc M-fence -/

open AlternatingSelections

example : (Shape.nFence 0).Accepts [true] :=
  ((Shape.nFence 0).accepts_iff _).mpr ⟨(), rfl⟩

example : (Shape.mFence 2).Accepts [true, false, true, true, false, true] :=
  ((Shape.mFence 2).accepts_iff _).mpr ⟨(1 : Fin 3), rfl⟩

example (w : List Bool) : ¬ (Shape.wFence 0).Accepts w := by
  rw [Shape.accepts_iff]
  rintro ⟨i, _⟩
  exact nomatch i
