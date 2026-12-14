/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Basis.OrthonormalPerturbation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module Submodule

namespace MathlibExtTest.LinearAlgebra.Basis.OrthonormalPerturbation

variable {𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (b : OrthonormalBasis ι 𝕜 E)

-- The strict inequality gives an actual basis, since the family has the correct size.
example (v : ι → E) (h : ∀ i, ‖b i - v i‖ < (√(Fintype.card ι : ℝ))⁻¹) :
    ∃ c : Basis ι 𝕜 E, ⇑c = v :=
  ⟨basisOfLinearIndependentOfCardEqFinrank (b.linearIndependent_of_norm_sub_lt_inv_sqrt_card v h)
    (finrank_eq_card_basis b.toBasis).symm, coe_basisOfLinearIndependentOfCardEqFinrank ..⟩

-- A constant-coordinate normal gives an explicit dependent perturbation attaining every bound.
example : ∃ v : ι → E, ¬ LinearIndependent 𝕜 v ∧
    ∀ i, ‖b i - v i‖ = (√(Fintype.card ι : ℝ))⁻¹ := by
  let r := (√(Fintype.card ι : ℝ))⁻¹
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let c : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun _ ↦ (r : 𝕜))
  let w := b.repr.symm c
  have hc (i : ι) : ‖(b.repr w) i‖ = r := by
    simp [w, c, r]
  have hw : ‖w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    simp [hc, r, inv_pow, Real.sq_sqrt hn.le, hn.ne']
  have hflat (i : ι) : ‖inner 𝕜 w (b i)‖ = r := by
    rw [norm_inner_symm, ← b.repr_apply_apply]; exact hc i
  let v (i : ι) := (𝕜 ∙ w)ᗮ.starProjection (b i)
  have hd := (b.dependent_within_iff_projection v).mpr ⟨w, hw, fun i ↦ ⟨hflat i, rfl⟩⟩
  refine ⟨v, hd.1, fun i ↦ ?_⟩
  simp only [v, starProjection_orthogonal_val, sub_sub_cancel, starProjection_unit_singleton 𝕜 hw,
    norm_smul, hw, mul_one, hflat, r]

end MathlibExtTest.LinearAlgebra.Basis.OrthonormalPerturbation
