/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.InterleavedCode
import CSLibExt.Coding.LinearCode
import Mathlib.Algebra.Field.ZMod

/-! # Regression tests for interleaved linear codes -/

namespace Cslib.CodingTheory.InterleavedCodeTests

private def repetition (R : Type) [Ring R] : Submodule R (Fin 3 → R) where
  carrier := {x | ∀ i, x i = x 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' hx hy i := by simp only [Pi.add_apply, hx i, hy i]
  smul_mem' a _ hx i := by simp only [Pi.smul_apply, hx i]

private abbrev Blocks := Fin 3 → Fin 2 → ℤ

-- Two different constant rows are allowed; a nonconstant second row alone is enough to fail.
example : (fun _ ↦ ![2, 5] : Blocks) ∈ interleave (repetition ℤ) :=
  mem_interleave.mpr fun _ _ ↦ rfl

example : (fun i ↦ ![2, if i = 0 then 5 else 0] : Blocks) ∉ interleave (repetition ℤ) := by
  intro h
  have hrow : ∀ i : Fin 3, (if i = 0 then (5 : ℤ) else 0) = 5 := mem_interleave.mp h 1
  exact (by decide : (0 : ℤ) ≠ 5) (hrow 1)

-- Both rows differ in every column: count three columns, not six entries. Any distinct
-- pair in this interleaving differs in every column, since the rows are constant.
example :
    (⨅ (W ∈ interleave (κ := Fin 2) (repetition ℤ))
      (V ∈ interleave (κ := Fin 2) (repetition ℤ)) (_ : W ≠ V),
        (hammingDist W V : ℕ∞)) = 3 := by
  refine le_antisymm ?_ ?_
  · let W : Blocks := fun _ _ ↦ 1
    have hW : W ∈ interleave (repetition ℤ) := mem_interleave.mpr fun _ _ ↦ rfl
    have h0 : (0 : Blocks) ∈ interleave (repetition ℤ) := Submodule.zero_mem _
    have hne : W ≠ 0 := by decide
    have hdist : (hammingDist W 0 : ℕ∞) = 3 := by decide
    exact ((iInf₂_le _ hW).trans ((iInf₂_le _ h0).trans (iInf_le _ hne))).trans_eq hdist
  · simp only [le_iInf_iff]
    intro W hW V hV hne
    have hW' (r : Fin 2) : ∀ i : Fin 3, W i r = W 0 r := mem_interleave.mp hW r
    have hV' (r : Fin 2) : ∀ i : Fin 3, V i r = V 0 r := mem_interleave.mp hV r
    have hd (i : Fin 3) : W i ≠ V i := by
      intro heq
      apply hne
      funext j r
      rw [hW' r j, hV' r j, ← hW' r i, ← hV' r i, heq]
    simp [hammingDist, hd]

-- With all rows allowed, disjoint disagreements in the two rows occupy two columns,
-- though each row has distance one from the zero row.
example : ∃ W ∈ interleave (κ := Fin 2) (⊤ : Submodule ℤ (Fin 3 → ℤ)),
    hammingDist W 0 = 2 ∧ ∀ r, hammingDist (fun i ↦ W i r) 0 = 1 := by
  refine ⟨![![1, 0], ![0, 1], ![0, 0]], mem_interleave.mpr (fun _ ↦ Submodule.mem_top), ?_⟩
  decide

-- With no rows there is just one possible word, even when the base code has distinct words.
example :
    (⨅ (W ∈ interleave (κ := Fin 0) (repetition ℤ))
      (V ∈ interleave (κ := Fin 0) (repetition ℤ)) (_ : W ≠ V),
        (hammingDist W V : ℕ∞)) = ⊤ := by
  apply top_unique
  simp only [le_iInf_iff]
  intro W _ V _ hne
  exact (hne (funext fun _ ↦ funext fun r ↦ Fin.elim0 r)).elim

example (W : Fin 3 → Fin 0 → ℤ) : W ∈ interleave (repetition ℤ) :=
  mem_interleave.mpr fun r ↦ Fin.elim0 r

-- The zero base code also gives no distinct interleaved pair, even with two rows.
example :
    (⨅ (W ∈ interleave (κ := Fin 2) (⊥ : Submodule ℤ (Fin 3 → ℤ)))
      (V ∈ interleave (κ := Fin 2) (⊥ : Submodule ℤ (Fin 3 → ℤ))) (_ : W ≠ V),
        (hammingDist W V : ℕ∞)) = ⊤ := by
  apply top_unique
  simp only [le_iInf_iff]
  intro W hW V hV hne
  apply (hne ?_).elim
  funext i r
  exact congrFun (((Submodule.mem_bot ℤ).mp (mem_interleave.mp hW r)).trans
    ((Submodule.mem_bot ℤ).mp (mem_interleave.mp hV r)).symm) i

-- Compute −3·222 + 2·555 = 444 independently, then use the public row-combination theorem.
example : (∑ r : Fin 2, ![-3, 2] r • (fun _ : Fin 3 ↦ (![2, 5] : Fin 2 → ℤ) r)) =
    (fun _ ↦ (4 : ℤ)) := by decide

example : (∑ r : Fin 2, ![-3, 2] r • (fun _ : Fin 3 ↦ (![2, 5] : Fin 2 → ℤ) r)) ∈
    repetition ℤ :=
  sum_smul_rows_mem (W := (fun _ ↦ ![2, 5] : Blocks))
    (mem_interleave.mpr fun _ _ ↦ rfl) ![-3, 2]

-- A field-valued client can pass a lower bound from the existing LinearCode API through the
-- interleaving theorem without unfolding either Atlas definition.
example {C : Submodule (ZMod 2) (Fin 3 → ZMod 2)} (h : 2 ≤ LinearCode.minDist C) :
    2 ≤ ⨅ (W ∈ interleave (κ := Fin 2) C) (V ∈ interleave (κ := Fin 2) C) (_ : W ≠ V),
      (hammingDist W V : ℕ∞) := by
  rw [minDist_interleave]
  simpa only [le_iInf_iff] using LinearCode.le_minDist_iff.mp h

end Cslib.CodingTheory.InterleavedCodeTests
