/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.MultiblockWozencraft
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Three-block coverage and a four-block distance bound -/

namespace Cslib.CodingTheory.MultiblockWozencraftTests

open MultiblockWozencraft LinearCode

private abbrev F := ZMod 2
private def φ := (LinearEquiv.funUnique (Fin 1) F F).symm
private def a : Fin 2 → F := ![1, 0]
private def word (p : Fin 3 × Fin 1) : F := ![1, 1, 0] p.1
private def missed (p : Fin 3 × Fin 1) : F := ![0, 1, 0] p.1

-- The zero in the slope tuple is allowed. The word 110 uniquely determines the slopes (1,0).
example : word ∈ (encoder φ a).range ∧ ∀ b, word ∈ (encoder φ b).range → b = a := by
  have ha : word ∈ (encoder φ a).range := ⟨1, by decide⟩
  refine ⟨ha, fun b hb ↦ ?_⟩
  by_contra h
  have hz := Submodule.disjoint_def.mp ((packing φ 2).2.1 b a h) _ hb ha
  exact (by decide : word ≠ 0) hz

-- 010 is nonzero but outside every member: its first block is zero.
example : ∀ b : Fin 2 → F, missed ∉ (encoder φ b).range := by
  have h := (packing φ 2).2.2 missed (by decide)
  simpa only [ite_eq_left (by decide : (fun i ↦ missed (0, i)) = 0)] using h

-- Over GF(4), four two-bit blocks give 64 slope tuples; at most 8+28=36 have distance below 3.
private abbrev E := GaloisField 2 2
private noncomputable def ψ : E ≃ₗ[F] (Fin 2 → F) :=
  (Module.finBasisOfFinrankEq F E (GaloisField.finrank 2 (by decide : 2 ≠ 0))).equivFun

example : Set.ncard {b : Fin 3 → E | minDist (encoder ψ b).range < 3} ≤ 36 ∧
    ∃ b : Fin 3 → E, Module.finrank F (encoder ψ b).range = 2 ∧
      3 ≤ minDist (encoder ψ b).range := by
  constructor
  · have h := packing_bad_count (fun b : Fin 3 → E ↦ (encoder ψ b).range) (packing ψ 3).2.1 3
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    apply h.trans
    decide
  · exact exists_good ψ 3 3 (by decide)

end Cslib.CodingTheory.MultiblockWozencraftTests
