/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.InstructionNets
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Finite tables of instruction words -/

open scoped Matrix.Norms.L2Operator Pointwise
open MathlibExt.QuantumInformation.Finite

namespace MathlibExtTest.QuantumInformation.Finite.InstructionNets

private abbrev Gate := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def minusId : Gate :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp), by simp [Matrix.det_neg]⟩⟩

private lemma minusId_ne_one : minusId ≠ 1 := by
  intro he
  have h := congrArg (fun g : Gate ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) he
  norm_num [minusId] at h

-- At length zero the table contains only the identity, regardless of the alphabet.
-- At the first positive length it also contains the specified central gate.
example : minusId ∉ (insert (1 : Gate) ({minusId} : Finset Gate)) ^ 0 ∧
    minusId ∈ (insert (1 : Gate) ({minusId} : Finset Gate)) ^ 1 := by simp [minusId_ne_one]

-- With G = {-I}, a single unpadded instruction gives only -I.  Padding must retain
-- the shorter empty word at positive depths as well.
example : (1 : Gate) ∉ ({minusId} : Finset Gate) ^ 1 ∧
    ∀ l : ℕ, (1 : Gate) ∈ (insert 1 ({minusId} : Finset Gate)) ^ l := by
  constructor
  · simpa using Ne.symm minusId_ne_one
  · intro l
    exact Finset.pow_subset_pow_right (Finset.mem_insert_self ..) (Nat.zero_le l) (by simp)

-- A single cutoff works simultaneously for both targets, with no choice of global phase.
example {G : Finset Gate} (hG : IsInstructionSet G) : ∃ l : ℕ,
    ∀ U ∈ ({1, minusId} : Finset Gate), ∃ V ∈ (insert 1 G) ^ l,
      ‖(U : Matrix (Fin 2) (Fin 2) ℂ) - ↑V‖ < 1 / 100 := by
  obtain ⟨l, hl⟩ := hG.exists_finite_word_net (by norm_num : (0 : ℝ) < 1 / 100)
  exact ⟨l, fun U _ ↦ hl U⟩

end MathlibExtTest.QuantumInformation.Finite.InstructionNets
