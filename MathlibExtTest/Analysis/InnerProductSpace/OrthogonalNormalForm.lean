/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.InnerProductSpace.OrthogonalNormalForm

/-!
# Tests for the normal form of an orthogonal transformation
-/

@[expose] public section

open Module Submodule
open scoped InnerProductSpace

namespace MathlibExtTest.Analysis.InnerProductSpace.OrthogonalNormalForm

-- The normal form in `EuclideanSpace ℝ (Fin 3)`.
example (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∃ (k : ℕ) (W : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      (∀ i j, i ≠ j → W i ⟂ W j) ∧ (⨆ i, W i) = ⊤ ∧ ∀ i, T.IsRotationBlock (W i) :=
  T.exists_isRotationBlock

-- The blocks of `T` restricted to an invariant subspace, here the whole space for `-id`.
example : ∃ (k : ℕ) (W : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
    (∀ i j, i ≠ j → W i ⟂ W j) ∧ (⨆ i, W i) = ⊤ ∧
      ∀ i, (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] _).IsRotationBlock (W i) :=
  (LinearIsometryEquiv.neg ℝ).exists_isRotationBlock_of_mapsTo fun _ _ ↦ mem_top

-- For the identity of `ℝ`, the whole line is a rotation block with `ε = 1`.
example : (LinearIsometryEquiv.refl ℝ ℝ).IsRotationBlock ⊤ := by
  refine ⟨fun _ _ ↦ mem_top, Or.inl ⟨?_, 1, Or.inl rfl, fun w _ ↦ by simp⟩⟩
  rw [finrank_top, finrank_self]

-- Each block of a rotation block decomposition is invariant.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V ≃ₗᵢ[ℝ] V) : ∃ (k : ℕ) (W : Fin k → Submodule ℝ V), (⨆ i, W i) = ⊤ ∧
      ∀ i, ∀ w ∈ W i, T w ∈ W i := by
  obtain ⟨k, W, -, hsup, hW⟩ := T.exists_isRotationBlock
  exact ⟨k, W, hsup, fun i ↦ (hW i).1⟩

-- A proper invariant subspace: for the identity, every subspace `U` is invariant, and the blocks
-- decompose exactly `U`.
example (U : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ (k : ℕ) (W : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      (∀ i j, i ≠ j → W i ⟂ W j) ∧ (⨆ i, W i) = U ∧
        ∀ i, (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))).IsRotationBlock (W i) :=
  (LinearIsometryEquiv.refl ℝ _).exists_isRotationBlock_of_mapsTo fun _ hx ↦ hx

-- The angle `π` is excluded from planar blocks: `-id` on a plane is not a single rotation block.
example : ¬ (LinearIsometryEquiv.neg ℝ :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).IsRotationBlock ⊤ := by
  rintro ⟨-, ⟨h1, -⟩ | ⟨e₁, e₂, θ, hθ, hθπ, -, he₂, h12, -, hT, -⟩⟩
  · rw [finrank_top, finrank_euclideanSpace_fin] at h1
    exact absurd h1 (by norm_num)
  · have h := congrArg (fun v ↦ ⟪v, e₂⟫_ℝ) hT
    simp only [LinearIsometryEquiv.coe_neg, inner_neg_left, inner_add_left,
      real_inner_smul_left, h12, real_inner_self_eq_norm_sq, he₂] at h
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
    norm_num at h
    linarith

section QuarterTurn

local notation "b₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "b₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- The quarter-turn `(x₀, x₁) ↦ (-x₁, x₀)` of the plane. -/
private noncomputable def quarterTurn :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[-x 1, x 0]
  invFun x := !₂[x 1, -x 0]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [add_comm]

private theorem quarterTurn_b₀ : quarterTurn b₀ = b₁ := by
  ext i; fin_cases i <;> simp [quarterTurn]

private theorem quarterTurn_b₁ : quarterTurn b₁ = -b₀ := by
  ext i; fin_cases i <;> simp [quarterTurn]

-- A planar block at an interior angle: the quarter-turn sends the first basis vector to the second
-- and the second to minus the first, so the whole plane is a single rotation block at `θ = π / 2`,
-- with `cos θ = 0` and `sin θ = 1`, and the two images match the signs of the planar branch.
example : quarterTurn.IsRotationBlock ⊤ := by
  refine ⟨fun _ _ ↦ mem_top, Or.inr ⟨b₀, b₁, Real.pi / 2, by positivity,
    by linarith [Real.pi_pos], by simp, by simp, by simp [EuclideanSpace.inner_single_left], ?_, ?_,
    ?_⟩⟩
  · refine (eq_top_iff.mpr fun x _ ↦ ?_).symm
    have hx : x = x 0 • b₀ + x 1 • b₁ := by ext i; fin_cases i <;> simp
    rw [hx]
    exact add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
  · simp [quarterTurn_b₀]
  · simp [quarterTurn_b₁]

end QuarterTurn

end MathlibExtTest.Analysis.InnerProductSpace.OrthogonalNormalForm
