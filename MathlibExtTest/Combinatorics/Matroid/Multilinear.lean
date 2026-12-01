/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.Multilinear
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Finiteness.Basic

open Matroid

namespace MultilinearMatroidTests

private abbrev LoopMatroid := loopyOn ({false} : Set Bool)

private def zeroRep : MultilinearRepresentation ℚ LoopMatroid where
  V := ℚ
  scale := 2
  scale_pos := by decide
  space := fun _ ↦ ⊥
  finrank_eq := by
    intro S
    have hs : (⨆ _ : S, (⊥ : Submodule ℚ ℚ)) = ⊥ :=
      le_antisymm (iSup_le fun _ ↦ le_rfl) bot_le
    have hd := congrArg (fun W : Submodule ℚ ℚ ↦ Module.finrank ℚ W) hs
    change Module.finrank ℚ (⨆ _ : S, ⊥ : Submodule ℚ ℚ) = _
    rw [hd, finrank_bot, eRk_loopyOn, ENat.toNat_zero, Nat.mul_zero]

private def loop : LoopMatroid.E := ⟨false, by simp⟩

example : zeroRep.space loop = ⊥ :=
  zeroRep.space_eq_bot_of_isLoop (loopyOn_isLoop_iff.mpr (by simp [loop]))

example : ¬ IsCArrangement zeroRep.scale zeroRep.space := by
  intro h
  exact (loopless_iff_forall_not_isLoop.mp (zeroRep.isCArrangement_iff.mp h))
    loop.1 loop.2 (loopyOn_isLoop_iff.mpr (by simp [loop]))

private abbrev FreePoint := freeOn ({true} : Set Bool)

private def point : FreePoint.E := ⟨true, by simp⟩

private theorem point_nonloop : FreePoint.IsNonloop true :=
  freeOn_isNonloop_iff.mpr (by simp)

private instance : FreePoint.Loopless := by
  apply loopless_iff_forall_isNonloop.mpr
  intro e he
  exact freeOn_isNonloop_iff.mpr (by simpa only [freeOn_ground] using he)

private def planeRep : MultilinearRepresentation ℚ FreePoint where
  V := Fin 2 → ℚ
  scale := 2
  scale_pos := by decide
  space := fun _ ↦ ⊤
  finrank_eq := by
    intro S
    obtain hS | ⟨e, he⟩ := S.eq_empty_or_nonempty
    · subst S
      have hs : (⨆ _ : (∅ : Set FreePoint.E), (⊤ : Submodule ℚ (Fin 2 → ℚ))) = ⊥ := by
        refine le_antisymm (iSup_le fun i ↦ ?_) bot_le
        exact (Set.notMem_empty i.1 i.2).elim
      have hd := congrArg (fun W : Submodule ℚ (Fin 2 → ℚ) ↦ Module.finrank ℚ W) hs
      simp only [hd, finrank_bot, Set.image_empty, eRk_empty, ENat.toNat_zero, Nat.mul_zero]
    · have hsum : (⨆ _ : S, (⊤ : Submodule ℚ (Fin 2 → ℚ))) = ⊤ := by
        exact top_le_iff.mp (le_iSup (fun _ : S ↦ ⊤) ⟨e, he⟩)
      have heq (i : FreePoint.E) : i.1 = true := by
        simpa only [freeOn_ground, Set.mem_singleton_iff] using i.2
      have himage : Subtype.val '' S = {true} := by
        ext x
        constructor
        · rintro ⟨i, _, rfl⟩
          exact Set.mem_singleton_iff.mpr (heq i)
        · intro hx
          exact ⟨e, he, (heq e).trans (Set.mem_singleton_iff.mp hx).symm⟩
      have hd := congrArg (fun W : Submodule ℚ (Fin 2 → ℚ) ↦ Module.finrank ℚ W) hsum
      rw [hd, himage, point_nonloop.eRk_eq, finrank_top, Module.finrank_pi]
      rfl

example : Module.finrank ℚ (planeRep.space point) = 2 := by
  have h := planeRep.finrank_space point
  change Module.finrank ℚ (planeRep.space point) = 2 * (FreePoint.eRk {true}).toNat at h
  simpa only [point_nonloop.eRk_eq, ENat.toNat_one, Nat.mul_one] using h

example : IsCArrangement planeRep.scale planeRep.space :=
  planeRep.isCArrangement_iff.mpr inferInstance

example : IsMultilinearOver ℚ FreePoint := by
  apply isMultilinearOver_iff_exists_cArrangement.mpr
  exact ⟨planeRep.scale, planeRep, rfl, planeRep.isCArrangement_iff.mpr inferInstance⟩

end MultilinearMatroidTests
