/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Combinatorics.Enumerative.KingPermutationsComplete

namespace MetaMathlibExt

-- In one-based notation these are 13524 and its value complement 53142.
private def σ : Equiv.Perm (Fin 5) :=
  ⟨![0, 2, 4, 1, 3], ![0, 3, 1, 4, 2], by decide, by decide⟩

private def τ : Equiv.Perm (Fin 5) := σ.trans Fin.revPerm

example : ¬ ContainsFlatPOPBelow σ 1 ∧ ¬ ContainsFlatPOPAbove τ 1 := by
  have second : ∀ f : Fin 4 ↪o Fin 5, (f 1 : ℕ) ≤ 2 := by
    intro f
    have h₁ : (f 1 : ℕ) < f 2 := f.strictMono (by decide : (1 : Fin 4) < 2)
    have h₂ : (f 2 : ℕ) < f 3 := f.strictMono (by decide : (2 : Fin 4) < 3)
    have h₃ := (f 3).isLt
    omega
  have firstTwo : ∀ a b : Fin 5, a < b → (b : ℕ) ≤ 2 → σ a < σ b ∧ τ b < τ a := by
    decide
  constructor
  · rintro ⟨f, hf⟩
    exact (firstTwo _ _ (f.strictMono (by decide)) (second f)).1.not_gt (hf 0 (by decide))
  · rintro ⟨f, hf⟩
    exact (firstTwo _ _ (f.strictMono (by decide)) (second f)).2.not_gt (hf 0 (by decide))

end MetaMathlibExt
