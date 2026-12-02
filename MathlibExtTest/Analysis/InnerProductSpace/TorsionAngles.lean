/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.TorsionAngles

/-!
# Tests for torsion angles of orthogonal transformations
-/

@[expose] public section

namespace MathlibExtTest.Analysis.InnerProductSpace.TorsionAngles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

-- The conjugacy classification.
example (T S : V ≃ₗᵢ[ℝ] V) :
    T.torsionAngles = S.torsionAngles ↔ ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ x, S (Q x) = Q (T x) :=
  T.torsionAngles_eq_iff_exists_conj S

-- Every linear isometry is conjugate to its inverse.
example (T : V ≃ₗᵢ[ℝ] V) : ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ x, T (Q x) = Q (T.symm x) :=
  T.exists_conj_symm

-- All torsion angles of the identity are `0`.
example : ∀ θ ∈ (LinearIsometryEquiv.refl ℝ V).torsionAngles, θ = 0 := by
  intro θ hθ
  obtain ⟨k, W, hW⟩ := (LinearIsometryEquiv.refl ℝ V).exists_isRotationBlockDecomposition
  rw [← hW.blockAngles_eq_torsionAngles, LinearIsometryEquiv.mem_blockAngles] at hθ
  obtain ⟨i, rfl⟩ := hθ
  exact LinearIsometryEquiv.rotationBlockAngle_eq_zero (hW.isRotationBlock i) fun _ _ ↦ rfl

-- All torsion angles of `-id` are `π`.
example : ∀ θ ∈ (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V).torsionAngles, θ = Real.pi := by
  intro θ hθ
  obtain ⟨k, W, hW⟩ := (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V).exists_isRotationBlockDecomposition
  rw [← hW.blockAngles_eq_torsionAngles, LinearIsometryEquiv.mem_blockAngles] at hθ
  obtain ⟨i, rfl⟩ := hθ
  exact LinearIsometryEquiv.rotationBlockAngle_eq_pi (hW.isRotationBlock i) fun _ _ ↦ rfl

-- Torsion angles lie in `[0, π]`, and conjugate maps share them.
example (T Q : V ≃ₗᵢ[ℝ] V) {θ : ℝ} (hθ : θ ∈ T.torsionAngles) :
    θ ∈ (Q.symm.trans (T.trans Q)).torsionAngles ∧ θ ∈ Set.Icc 0 Real.pi := by
  refine ⟨?_, LinearIsometryEquiv.mem_Icc_of_mem_torsionAngles hθ⟩
  rwa [← LinearIsometryEquiv.torsionAngles_eq_of_conj (T := T) (S := Q.symm.trans (T.trans Q)) Q
    fun x ↦ by simp]

-- Conjugacy in the group of linear isometries.
example (T : V ≃ₗᵢ[ℝ] V) : IsConj T T⁻¹ := T.isConj_inv

end MathlibExtTest.Analysis.InnerProductSpace.TorsionAngles
