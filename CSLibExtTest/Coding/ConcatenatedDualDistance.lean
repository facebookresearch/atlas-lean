/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ConcatenatedDualDistance
import Mathlib.Algebra.Field.ZMod

/-! # Dual distance of codes built by blockwise encoding -/

namespace Cslib.CodingTheory.ConcatenatedDualDistanceTests

open LinearCode Module

-- Apply an arbitrary inner linear encoder to the symbols of an arbitrary linear outer code.
private abbrev blockMap {F A : Type*} [Field F] [AddCommGroup A] [Module F A] {n : ℕ}
    (B : Type*) (enc : A →ₗ[F] (Fin n → F)) : (B → A) →ₗ[F] (B × Fin n → F) :=
  (LinearEquiv.curry F F B (Fin n)).symm.toLinearMap.comp (enc.compLeft B)

private theorem bound_for_encoder {F A B : Type*} [Field F] [Finite F] [DecidableEq F]
    [AddCommGroup A] [Module F A] [Fintype B] [Nonempty B] {n : ℕ}
    (outer : Submodule F (B → A)) (enc : A →ₗ[F] (Fin n → F)) (hk : finrank F enc.range < n) :
    (dual (outer.map (blockMap B enc))).minDist ≤ ↑(finrank F enc.range + 1) := by
  have h := dual_minDist_le_of_inner_blocks enc.range (outer.map (blockMap B enc)) (by
    rintro _ ⟨w, _, rfl⟩ b
    exact ⟨w b, rfl⟩) hk
  exact h.1.trans h.2

-- A one-bit message is repeated twice by the outer code, then each symbol is repeated twice
-- by the inner code. The concatenated dual achieves the bound 2, measured on individual bits.
private abbrev K := ZMod 2
private abbrev rep : K →ₗ[K] (Fin 2 → K) := LinearMap.pi fun _ ↦ LinearMap.id
private abbrev C : LinearCode K (Fin 2 × Fin 2) := rep.range.map (blockMap (Fin 2) rep)

private lemma dim_rep : finrank K rep.range = 1 :=
  (LinearMap.finrank_range_of_inj (f := rep) (fun _ _ h ↦ congrFun h 0)).trans (finrank_self K)

example : C.dual.minDist = 2 := by
  apply le_antisymm
  · have h := bound_for_encoder rep.range rep (by rw [dim_rep]; decide)
    change C.dual.minDist ≤ ↑(finrank K rep.range + 1) at h
    norm_num [dim_rep] at h
    exact h
  · rw [minDist_eq_minWeight, le_minWeight_iff]
    intro w hw hne
    have h1 : (1 : Fin 2 × Fin 2 → K) ∈ C := ⟨rep 1, ⟨1, rfl⟩, rfl⟩
    have hsum : ∑ i, w i = 0 := by simpa [dotProduct] using mem_dual.mp hw _ h1
    have h : ∀ v : Fin 2 × Fin 2 → K, v ≠ 0 → (∑ i, v i) = 0 → 2 ≤ hammingNorm v := by decide
    exact_mod_cast h w hne hsum

-- A check on the second block is nonzero and vanishes on the first block.
example : (fun z : Fin 2 × Fin 2 ↦ if z.1 = 1 then (1 : K) else 0) ∈ C.dual := by
  apply singleBlock_mem_dual rep.range C (1 : Fin 2) (u := fun _ ↦ 1)
  · rintro _ ⟨w, _, rfl⟩
    exact ⟨w 1, rfl⟩
  · apply mem_dual.mpr
    rintro _ ⟨x, rfl⟩
    exact (show ∀ t : K, (fun _ : Fin 2 ↦ (1 : K)) ⬝ᵥ rep t = 0 by decide) x

end Cslib.CodingTheory.ConcatenatedDualDistanceTests
