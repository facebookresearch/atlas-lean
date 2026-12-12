/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NilpotentSubspaceDimension
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Module

namespace MathlibExtTest.LinearAlgebra.Matrix.NilpotentSubspaceDimension

-- The bound still applies when the field has fewer than n elements.
example (V : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))) (h : 4 ≤ finrank (ZMod 2) V) :
    ∃ A ∈ V, ¬ IsNilpotent A := by
  by_contra! hn
  have hb := finrank_le_choose_two_of_forall_isNilpotent V hn
  change finrank (ZMod 2) V ≤ 3 at hb
  omega

-- Strictly upper triangular in order three is an extremizer, not merely a square-zero space:
-- a length-three Jordan block has a nonzero square, even in characteristic two.
example : let K := ZMod 2
    let J : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    finrank (ZMod 2) (strictUpperSubspace (ZMod 2) 3) = 3 ∧
      J ∈ strictUpperSubspace (ZMod 2) 3 ∧ IsNilpotent J ∧ J ^ 2 ≠ 0 := by
  intro K J
  have hm : J ∈ strictUpperSubspace (ZMod 2) 3 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (False.elim ((by decide : ¬ _) hij))
  obtain ⟨hd, hn⟩ := strictUpperSubspace_attains_bound (ZMod 2) 3
  refine ⟨hd, hm, hn J hm, fun h ↦ ?_⟩
  have he := congrFun (congrFun h 0) 2
  norm_num [sq, J, Matrix.mul_apply, Fin.sum_univ_succ] at he

-- Pointwise nilpotent does not require simultaneous strict triangularization. Every member
-- of this two-parameter pencil is nilpotent, but its two generators have no common kernel line.
example (K : Type*) [Field K] :
    let M (s t : K) : Matrix (Fin 3) (Fin 3) K := !![0, s, 0; t, 0, s; 0, -t, 0]
    (∀ s t, IsNilpotent (M s t)) ∧
      ∀ x : Fin 3 → K, M 1 0 *ᵥ x = 0 → M 0 1 *ᵥ x = 0 → x = 0 := by
  intro M
  constructor
  · intro s t; refine ⟨3, ?_⟩; apply Matrix.ext; intro i j
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_succ]
    fin_cases i <;> fin_cases j <;> simp [M] <;> first | exact Or.inl (by ring) | ring
  · intro x hA hB
    have h₀ := congrFun hB 1
    have h₁ := congrFun hA 0
    have h₂ := congrFun hA 1
    simp [M, mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁ h₂
    funext i; fin_cases i <;> assumption

end MathlibExtTest.LinearAlgebra.Matrix.NilpotentSubspaceDimension
