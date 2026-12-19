/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TightRepeatedFactorSpacing
public meta import MathlibExt.Combinatorics.Words.TightRepeatedFactorSpacing

open RepeatPack
private def pat (i : Fin 3) := i.val%2
example : Period pat 2 := by unfold Period pat; decide
example : ¬Period pat 1 := by intro h; have eq := h 0 1 rfl; exact (by decide : pat 0≠pat 1) eq
example : At pat (fun i => i%2) 7 4 := by unfold At pat; decide
example : ¬∃ z : Nat → Nat,At pat z 4 0 ∧ At pat z 4 1 := by
  rintro ⟨z,a,b⟩; have x := a.2 (1 : Fin 3); have y := b.2 (0 : Fin 3)
  exact (by decide : pat 1≠pat 0) (x.symm.trans y)
