/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneratedSemigroup
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

-- No word can start when there are no generators.
example (A : Fin 0 → Matrix (Fin 1) (Fin 1) ℕ) : generatedSemigroup A = ⊥ :=
  generatedSemigroup_eq_bot_of_isEmpty A

private def two : Fin 1 → Matrix (Fin 1) (Fin 1) ℕ := fun _ ↦ !![2]

-- An empty tail gives the generator itself.
example : two 0 ∈ generatedSemigroup two :=
  (mem_generatedSemigroup_iff two).mpr ⟨0, [], rfl⟩

-- Every generated matrix has entry at least 2, excluding the ambient identity.
example : (1 : Matrix (Fin 1) (Fin 1) ℕ) ∉ generatedSemigroup two := by
  let S : Subsemigroup (Matrix (Fin 1) (Fin 1) ℕ) :=
    { carrier := {M | 2 ≤ M 0 0}
      mul_mem' := by
        intro X Y hX hY
        change 2 ≤ X 0 0 at hX
        change 2 ≤ Y 0 0 at hY
        change 2 ≤ (X * Y) 0 0
        simpa only [Matrix.mul_apply, Fin.sum_univ_one] using
          hX.trans (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) hY)) }
  have hS : generatedSemigroup two ≤ S :=
    generatedSemigroup_le_iff.mpr (fun _ ↦ by change 2 ≤ (2 : ℕ); exact le_rfl)
  intro h
  have h' := hS h
  change 2 ≤ (1 : Matrix (Fin 1) (Fin 1) ℕ) 0 0 at h'
  simp at h'

private def generators (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℕ :=
  if i = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0]

-- The two orders give different products: E₁₂ E₂₁ = E₁₁, but E₂₁ E₁₂ = E₂₂.
private theorem eval_zero_one : FreeSemigroup.lift generators ⟨0, [1]⟩ = !![1, 0; 0, 0] := by
  rw [FreeSemigroup.lift_mk_eq_foldl]
  change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℕ) * !![0, 0; 1, 0] = _
  rw [Matrix.mul_fin_two]
  rfl

example : FreeSemigroup.lift generators ⟨1, [0]⟩ = !![0, 0; 0, 1] := by
  rw [FreeSemigroup.lift_mk_eq_foldl]
  change (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) * !![0, 1; 0, 0] = _
  rw [Matrix.mul_fin_two]
  rfl

-- The forward product is generated but is not itself a generator.
example : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℕ) ∈ generatedSemigroup generators ∧
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℕ) ∉ Set.range generators := by
  constructor
  · exact (mem_generatedSemigroup_iff generators).mpr ⟨0, [1], eval_zero_one⟩
  · rintro ⟨i, hi⟩
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ ↦ M 0 0) hi
    by_cases h0 : i = 0 <;> simp [generators, h0] at h
