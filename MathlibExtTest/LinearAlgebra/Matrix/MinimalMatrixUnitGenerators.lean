/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MinimalMatrixUnitGenerators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

namespace Matrix.UnitGeneratorTests

open Finset Relation

-- Dimension two has just one possible size; in dimension three both endpoints occur.
example (m : ℕ) : (∃ A : Finset (Fin 2 × Fin 2), IsMinimalUnitGenerating ℚ A ∧ A.card = m) ↔
    m = 2 := by rw [exists_minimalUnitGenerating_card_iff ℚ (by decide)]; omega

example (m : ℕ) : (∃ A : Finset (Fin 3 × Fin 3), IsMinimalUnitGenerating (ZMod 2) A ∧ A.card = m) ↔
    m = 3 ∨ m = 4 := by rw [exists_minimalUnitGenerating_card_iff (ZMod 2) (by decide)]; omega

private def full : Finset (Fin 3 × Fin 3) := univ.filter fun e => e.1 ≠ e.2
private def five := full.erase (0, 1)

private theorem five_reach (i j : Fin 3) : ReflTransGen (fun a b => (a, b) ∈ five) i j := by
  by_cases h : i = j
  · subst j; exact .refl
  · by_cases missing : (i, j) = (0, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj missing
      exact (ReflTransGen.single (show (0, 2) ∈ five by decide)).tail (by decide)
    · exact .single (mem_erase.mpr ⟨missing, mem_filter.mpr ⟨mem_univ _, h⟩⟩)

-- Deleting 0→1 from all six arcs still generates: the missing unit is E₀₂ E₂₁.
example : Algebra.adjoin ℚ (unitsOnArcs ℚ full) = ⊤ ∧
    Algebra.adjoin ℚ (unitsOnArcs ℚ five) = ⊤ ∧ ¬ IsMinimalUnitGenerating ℚ full := by
  have hf := (matrixUnit_adjoin_path_span ℚ five).2.1.mpr five_reach
  have sub : five ⊆ full := erase_subset _ _
  refine ⟨(matrixUnit_adjoin_path_span ℚ full).2.1.mpr (fun i j =>
    ReflTransGen.mono (fun _ _ he => sub he) _ _ (five_reach i j)), hf, ?_⟩
  intro hm; exact (show (0, 1) ∉ five by decide) (hm.2.2 five sub hf (by decide))

private def chain : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

-- In a proper generated algebra the identity distinguishes the two conventions.
example : let G := unitsOnArcs ℚ chain
    let I := (1 : Matrix (Fin 3) (Fin 3) ℚ)
    single 0 1 (1 : ℚ) * single 1 2 1 = (single 0 2 1 : Matrix (Fin 3) (Fin 3) ℚ) ∧
    single 0 2 (1 : ℚ) ∈ NonUnitalAlgebra.adjoin ℚ G ∧
    I ∉ NonUnitalAlgebra.adjoin ℚ G ∧ I ∈ Algebra.adjoin ℚ G := by
  let R := fun i j : Fin 3 => (i, j) ∈ chain
  have hspan := (matrixUnit_adjoin_path_span ℚ chain).1
  have strict : ∀ i j : Fin 3, R i j → i < j := by decide
  have walk {i j} (hp : TransGen R i j) : i < j := by
    induction hp with
    | single h => exact strict _ _ h
    | tail _ h ih => exact lt_trans ih (strict _ _ h)
  refine ⟨by simp, ?_, ?_, one_mem _⟩
  · change single 0 2 (1 : ℚ) ∈ (NonUnitalAlgebra.adjoin ℚ (unitsOnArcs ℚ chain)).toSubmodule
    rw [hspan]; exact Submodule.subset_span ⟨(0, 2), (TransGen.single (show R 0 1 by decide)).tail
      (show R 1 2 by decide), rfl⟩
  · intro hI
    change (1 : Matrix (Fin 3) (Fin 3) ℚ) ∈ (NonUnitalAlgebra.adjoin ℚ _).toSubmodule at hI
    rw [hspan] at hI
    have hzero {M : Matrix (Fin 3) (Fin 3) ℚ} (hm : M ∈ Submodule.span ℚ
        ((fun e : Fin 3 × Fin 3 => single e.1 e.2 (1 : ℚ)) '' {e | TransGen R e.1 e.2})) :
        M 0 0 = 0 := by
      induction hm using Submodule.span_induction with
      | mem M h =>
        obtain ⟨⟨i, j⟩, hp, rfl⟩ := h; have hij := walk hp
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [single]
      | zero => rfl
      | add _ _ _ _ hx hy => simp [Matrix.add_apply, hx, hy]
      | smul _ _ _ hx => simp [Matrix.smul_apply, hx]
    have hz := hzero hI; simp at hz

end Matrix.UnitGeneratorTests
