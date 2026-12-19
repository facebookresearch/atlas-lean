/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Contiguous
import Mathlib.Data.Fin.VecNotation

/-! Nearest-site choices must be coordinated at ties if the assigned indices are to be monotone. -/

namespace Cslib.Algorithms.Lean.LineKMedian.ContiguousTests

private def p : Fin 4 → ℤ := ![-2,0,0,2]

example : ∃ f : Fin 4 → Fin 4, Monotone f ∧ ∀ i, f i ∈ ({0,3} : Finset (Fin 4)) ∧
    ∀ j ∈ ({0,3} : Finset (Fin 4)), (p i - p (f i)).natAbs ≤ (p i - p j).natAbs := by
  apply nearest_monotone
  · intro i j h; exact (by decide : ∀ a b : Fin 4, a ≤ b → p a ≤ p b) i j h
  · exact ⟨0,by decide⟩

end Cslib.Algorithms.Lean.LineKMedian.ContiguousTests
