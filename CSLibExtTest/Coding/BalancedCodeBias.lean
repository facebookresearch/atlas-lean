/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.BalancedCodeBias

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode Matrix

-- Uniform sampling of these indexed columns gives zero three times and one once.
-- Deduplicating would change the probability of one from 1/4 to 1/2.
private def G : Matrix (Fin 1) (Fin 4) (ZMod 2) := fun _ j ↦ if j = 3 then 1 else 0

private theorem test_nonzero (ℓ : Module.Dual (ZMod 2) (Fin 1 → ZMod 2)) (hℓ : ℓ ≠ 0) :
    ℓ 1 = 1 := by
  by_contra hn
  have hz : ℓ 1 = 0 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ hn
  apply hℓ
  apply LinearMap.ext
  intro x
  rcases (by decide : ∀ x : Fin 1 → ZMod 2, x = 0 ∨ x = 1) x with rfl | rfl
  · exact ℓ.map_zero
  · exact hz

private theorem mass_nonzero (ℓ : Module.Dual (ZMod 2) (Fin 1 → ZMod 2)) (hℓ : ℓ ≠ 0) :
    (((PMF.uniformFintype (Fin 4)).map (fun j ↦ ℓ (G.col j))) 1).toReal = 1/4 := by
  have he (j : Fin 4) : G.col j = if j = 3 then 1 else 0 := by
    split <;> rename_i h <;> funext i <;> simp [G, Matrix.col, h]
  norm_num [PMF.map_apply, tsum_fintype, Fin.sum_univ_four, he, test_nonzero ℓ hℓ]

private theorem duplicate_fixture : G.col 0 = G.col 1 ∧ IsSmallBiasGenerator G.col (1/4) ∧
    ¬ IsSmallBiasGenerator G.col 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro ℓ hℓ
    rw [mass_nonzero ℓ hℓ]
    norm_num
  · intro h
    let ℓ := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 1 ↦ ZMod 2) 0
    have hl : ℓ ≠ 0 := fun he ↦ (by decide : (1 : ZMod 2) ≠ 0) (DFunLike.congr_fun he 1)
    have hb := h ℓ hl
    rw [mass_nonzero ℓ hl] at hb
    norm_num at hb

-- The same generator matrix witnesses a sharp balance threshold for the generated code.
example : IsBalancedBinaryCode (ofGenerator G) (1/4) ∧ ¬ IsBalancedBinaryCode (ofGenerator G) 0 := by
  obtain ⟨_, hb, hn⟩ := duplicate_fixture
  have hi := hb.injective_encode (by norm_num)
  exact ⟨hb.isBalancedBinaryCode, fun h ↦ hn ((isBalancedBinaryCode_iff_isSmallBiasGenerator hi 0).mp h)⟩

-- When the message space has dimension zero, there are no nonzero tests. The zero test would
-- always return zero; incorrectly allowing it would make zero bias impossible even here.
example (g : Fin 3 → Fin 0 → ZMod 2) : IsSmallBiasGenerator g 0 := by
  intro ℓ hℓ
  exact (hℓ (Subsingleton.elim _ _)).elim
