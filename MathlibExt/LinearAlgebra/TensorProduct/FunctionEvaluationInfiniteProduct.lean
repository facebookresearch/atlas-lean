/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFiniteSpan
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tensor evaluation need not assemble infinitely many coefficient projections

For the full algebra of rational functions on `ℕ`, each coordinate of the function
`n ↦ Pi.single n 1` is itself a scalar function represented by a pure tensor. The
whole function with coefficients in `ℕ → ℚ` is not represented: its image contains an
infinite linearly independent family, whereas an evaluable tensor has finite-dimensional span.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace TensorEvaluationInfiniteProduct

local notation "S" => (⊤ : Subalgebra ℚ (ℕ → ℚ))

/-- The function whose value at each natural number is the corresponding coordinate vector. -/
def diagonal : ℕ → ℕ → ℚ := fun n ↦ Pi.single n (1 : ℚ)

/-- Given any finite family of coefficient vectors, some value of the diagonal function lies
outside its span. No restriction on the coordinate support of the generators is needed. -/
theorem exists_diagonal_not_mem_span (generators : Finset (ℕ → ℚ)) :
    ∃ n, diagonal n ∉ Submodule.span ℚ (↑generators : Set (ℕ → ℚ)) := by
  by_contra! h
  have hi : LinearIndependent ℚ diagonal := Pi.linearIndependent_single_one ℕ ℚ
  have hs : Set.range diagonal ⊆ (Submodule.span ℚ (↑generators : Set (ℕ → ℚ)) : Set (ℕ → ℚ)) :=
    Set.range_subset_iff.2 h
  let _ := hi.finite_of_le_span_finite diagonal (↑generators : Set (ℕ → ℚ)) hs
  exact not_finite ℕ

/-- Evaluating the scalar indicator tensor gives exactly the corresponding coefficient
projection of the diagonal function. -/
theorem tensorEvalPi_indicator (k : ℕ) :
    (S).tensorEvalPi ℚ ((⟨diagonal k, trivial⟩ : S) ⊗ₜ[ℚ] (1 : ℚ)) =
      fun n ↦ Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℚ) k (diagonal n) := by
  funext n
  simp only [Subalgebra.tensorEvalPi_apply, Subalgebra.tensorEval_tmul, smul_eq_mul, mul_one,
    Pi.evalAlgHom_apply]
  by_cases h : k = n
  · subst n
    rfl
  · simp [diagonal, h, Ne.symm h]

/-- The diagonal function is not in the evaluation range with product coefficients. -/
theorem diagonal_not_mem_tensorEvalPi_range :
    diagonal ∉ ((S).tensorEvalPi (ℕ → ℚ)).range := by
  intro h
  obtain ⟨P, ⟨generators, hgen⟩, hP⟩ :=
    (Subalgebra.mem_tensorEvalPi_top_range_iff_exists_fg diagonal).1 h
  obtain ⟨n, hn⟩ := exists_diagonal_not_mem_span generators
  rw [hgen] at hn
  exact hn (hP (Set.mem_range_self n))

/-- The simultaneous evaluator with product coefficients has strictly smaller range than
would be obtained by requiring representability of every coefficient projection separately. -/
theorem tensorEvalPi_range_ssubset_coordinatewise :
    (((S).tensorEvalPi (ℕ → ℚ)).range : Set (ℕ → ℕ → ℚ)) ⊂
      {f | ∀ k : ℕ, (fun n ↦ Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℚ) k (f n)) ∈
        ((S).tensorEvalPi ℚ).range} := by
  refine ⟨?_, ?_⟩
  · intro f hf k
    obtain ⟨z, rfl⟩ := (AlgHom.mem_range _).1 hf
    let project := Pi.evalAlgHom ℚ (fun _ : ℕ ↦ ℚ) k
    apply (AlgHom.mem_range _).2
    refine ⟨Algebra.TensorProduct.map (AlgHom.id ℚ S) project z, ?_⟩
    funext n
    exact DFunLike.congr_fun ((S).tensorEval_comp_map_coeff project n) z
  · intro h
    apply diagonal_not_mem_tensorEvalPi_range
    apply h
    intro k
    exact (AlgHom.mem_range _).2 ⟨_, tensorEvalPi_indicator k⟩

end TensorEvaluationInfiniteProduct
