/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.AffineListPruningGuarantee
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Pruning a non-singleton close list -/

namespace Cslib.CodingTheory.AffineListPruningGuaranteeTest

open AffineListPruningGuarantee Finset Module

private abbrev B := ZMod 2
private def C : Submodule B (Fin 2 → B) := LinearMap.range LinearMap.const
private def y : Fin 2 → B := ![0, 1]
private def constWord (b : B) (_ : Fin 2) := b

private theorem hc (b : B) : constWord b ∈ C := ⟨b,rfl⟩
private theorem close (b : B) : hammingDist y (constWord b) ≤ 1 := by revert b; decide +kernel

-- In the repetition code {00,11}, the received word 01 is close to both words at radius one.
-- A trial drawing only coordinate i recovers the constant word with value y(i); the union
-- of a trial for each coordinate recovers both. These are successful trials of length four.
private theorem keep (i : Fin 2) : constWord (y i) ∈ trial C y 1 (fun _ : Fin 4 ↦ i) := by
  apply isolated C y _ 1 (hc _) (close _) _ (by simp [constWord])
  apply bot_unique
  rintro v ⟨⟨b, rfl⟩, h⟩
  have h0 : b = 0 := h 0
  rw [h0, map_zero]; exact Submodule.zero_mem _

example : {constWord 0, constWord 1} ⊆
    univ.biUnion (fun i : Fin 2 ↦ trial C y 1 (fun _ : Fin 4 ↦ i)) := by
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact mem_biUnion.mpr ⟨0, mem_univ _, keep 0⟩
  · rw [mem_singleton] at hv; subst v
    exact mem_biUnion.mpr ⟨1, mem_univ _, keep 1⟩

-- The alphabet-free bound is 1/32 per word for four draws; the dimension condition holds
-- at equality (n=d=2, e=1, dim C=1). No assumption of a singleton close list is used.
example (b : B) : 1 / 32 ≤
    ((univ.filter (fun f : Fin 4 → Fin 2 ↦ constWord b ∈ trial C y 1 f)).card : ℝ) / 16 := by
  have dimC : finrank B C = 1 := by
    have hinj : Function.Injective (LinearMap.const : B →ₗ[B] Fin 2 → B) := fun x z h ↦ congrFun h 0
    change finrank B (LinearMap.const : B →ₗ[B] Fin 2 → B).range = 1
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  have hd (x : Fin 2 → B) (hx : x ∈ C) (hne : x ≠ 0) : 2 ≤ hammingNorm x := by
    obtain ⟨b, rfl⟩ := hx
    have : b ≠ 0 := by intro h; apply hne; rw [h, map_zero]
    simp [LinearMap.const_apply, hammingNorm, this]
  have h := isolation C C le_rfl (by decide : 0 < 2) (by decide : 2 ≤ 2) (by decide : 1 < 2)
    hd (by decide : 0 < 4) (by rw [dimC]) y (constWord b) (hc b) (close b)
  norm_num at h ⊢
  exact h

end Cslib.CodingTheory.AffineListPruningGuaranteeTest
