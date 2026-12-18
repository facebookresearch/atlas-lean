/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.GeneralizedReedSolomon
import Mathlib.Algebra.Field.ZMod

/-! # A shortened generalized Reed–Solomon code with unequal column multipliers -/

namespace Cslib.CodingTheory.GeneralizedReedSolomonTests

open GeneralizedReedSolomon Polynomial LinearCode

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev F := ZMod 7
private def α : Fin 3 → F := ![0, 1, 3]
private lemma hα : Function.Injective α := by decide
private def v (i : Fin 3) : Fˣ := Units.mk0 (![1, 2, 3] i)
  ((show ∀ j : Fin 3, (![1, 2, 3] j : F) ≠ 0 by decide) i)

-- The multipliers depend both on the input weights and on the three chosen nodes.
private theorem dual_values : (fun i ↦ (dualMultiplier hα v i : F)) = ![5, 5, 2] := by
  funext i
  change ((v i : F) * ∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ = _
  apply inv_eq_of_mul_eq_one_right
  revert i
  decide

example : Module.finrank F (GeneralizedReedSolomon.code α 2 v) = 2 ∧
    (GeneralizedReedSolomon.code α 2 v).minDist = 2 := code_parameters hα v (by decide) (by decide)

private lemma const_word (u : Fin 3 → Fˣ) {r : ℕ} (hr : 0 < r) :
    (fun i ↦ (u i : F)) ∈ GeneralizedReedSolomon.code α r u := by
  refine ⟨ReedSolomon.encode α 1, ReedSolomon.encode_mem_code α (by simpa using hr), ?_⟩
  funext i
  change (u i : F) * (1 : F[X]).eval (α i) = _
  simp

-- The weighted constant in the complementary code belongs to the actual Euclidean dual;
-- the unweighted constant does not.
example : let C := GeneralizedReedSolomon.code α 2 v
    (![5, 5, 2] : Fin 3 → F) ∈ C.dual ∧ (1 : Fin 3 → F) ∉ C.dual := by
  intro C
  constructor
  · change _ ∈ (GeneralizedReedSolomon.code α 2 v).dual
    rw [dual_code hα v (by decide), ← dual_values]
    exact const_word _ (by decide)
  · intro h
    have hz := mem_dual.mp h _ (const_word v (show 0 < 2 by decide))
    exact (by decide : (1 : Fin 3 → F) ⬝ᵥ (fun i ↦ (v i : F)) ≠ 0) hz

-- Dimension zero is included in the duality formula, not in the distance formula.
example : (GeneralizedReedSolomon.code α 0 v).dual =
    GeneralizedReedSolomon.code α 3 (dualMultiplier hα v) :=
  dual_code hα v (Nat.zero_le 3)

end Cslib.CodingTheory.GeneralizedReedSolomonTests
