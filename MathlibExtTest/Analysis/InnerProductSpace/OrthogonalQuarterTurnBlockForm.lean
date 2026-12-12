/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.OrthogonalQuarterTurnBlockForm
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

open Module Submodule

namespace MathlibExtTest.Analysis.InnerProductSpace.OrthogonalQuarterTurnBlockForm

-- Two simultaneous quarter turns, on a real four-dimensional space.
private abbrev V := EuclideanSpace ℂ (Fin 2)

private noncomputable def J : V ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 2 =>
    rotation ⟨Complex.I, by change Complex.I ∈ Metric.sphere 0 1; simp⟩

-- Both off-diagonal actions use the same isometry, and the inverse has a minus sign.
example : ∃ (E : Submodule ℝ V) (U : E ≃ₗᵢ[ℝ] ↥Eᗮ),
    finrank ℝ E = 2 ∧ E.map J.toLinearMap = Eᗮ ∧
    (∀ x : E, J (x : V) = (U x : V)) ∧ (∀ y : Eᗮ, J (y : V) = -((U.symm y : E) : V)) := by
  have hJ (v : V) : J (J v) = -v := by
    ext i
    change Complex.I * (Complex.I * v i) = -(v i)
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  obtain ⟨E, U, hdim, hE, h⟩ := J.exists_half_dimensional_block_form_of_sq_neg_id hJ
  have hd : finrank ℝ V = 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
    norm_num [V]
  exact ⟨E, U, by omega, hE, fun x => by simpa using h x 0,
    fun y => by simpa [U.adjoint_toLinearMap_eq_symm] using h 0 y⟩

-- No nontriviality assumption: in dimension zero the witness is the zero subspace.
example {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Subsingleton W] : ∃ E : Submodule ℝ W, E = ⊥ ∧ E = Eᗮ := by
  let K := LinearIsometryEquiv.refl ℝ W
  obtain ⟨E, _, _, hE, _⟩ := K.exists_half_dimensional_block_form_of_sq_neg_id
    (fun _ => Subsingleton.elim _ _)
  exact ⟨E, Subsingleton.elim _ _, (Submodule.map_id E).symm.trans hE⟩

end MathlibExtTest.Analysis.InnerProductSpace.OrthogonalQuarterTurnBlockForm
