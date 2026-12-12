/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.TensorProduct

open TensorProduct MathlibExt.RingTheory.PoincareDuality

variable {R₁ R₂ R₃ : Type*} [CommRing R₁] [Algebra ℝ R₁] [CommRing R₂] [Algebra ℝ R₂]
  [CommRing R₃] [Algebra ℝ R₃]
  {A₁ : ℕ → Submodule ℝ R₁} {A₂ : ℕ → Submodule ℝ R₂} {A₃ : ℕ → Submodule ℝ R₃}
  {deg₁ : R₁ →ₗ[ℝ] ℝ} {deg₂ : R₂ →ₗ[ℝ] ℝ} {deg₃ : R₃ →ₗ[ℝ] ℝ} {r₁ r₂ r₃ : ℕ}

/-- `ℝ ⊗ ℝ`, with the tensor product of the unit gradings, is a Poincaré duality algebra of
dimension `0`. -/
example : IsPoincareDualityAlgebra (tensorGrading unitGrading unitGrading) (0 + 0)
    (tensorDeg (LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id) :=
  isPoincareDualityAlgebra_unitGrading.tensorProduct isPoincareDualityAlgebra_unitGrading

/-- Iterated tensor products can be reassociated, as Poincaré duality algebras. -/
example (h₁ : IsPoincareDualityAlgebra A₁ r₁ deg₁) (h₂ : IsPoincareDualityAlgebra A₂ r₂ deg₂)
    (h₃ : IsPoincareDualityAlgebra A₃ r₃ deg₃) :
    IsPoincareDualityAlgebra (tensorGrading A₁ (tensorGrading A₂ A₃)) (r₁ + r₂ + r₃)
      (tensorDeg deg₁ (tensorDeg deg₂ deg₃)) :=
  ((h₁.tensorProduct h₂).tensorProduct h₃).of_algEquiv
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ R₁ R₂ R₃) map_assoc_tensorGrading tensorDeg_assoc

/-- Tensoring with `ℝ` and cancelling it recovers the original Poincaré duality algebra. -/
example (h₁ : IsPoincareDualityAlgebra A₁ r₁ deg₁) : IsPoincareDualityAlgebra A₁ (r₁ + 0) deg₁ :=
  (h₁.tensorProduct isPoincareDualityAlgebra_unitGrading).of_algEquiv
    (Algebra.TensorProduct.rid ℝ ℝ R₁) map_rid_tensorGrading tensorDeg_rid

/-- The Hodge–Riemann relations for `R₁ ⊗ R₂` and `R₂ ⊗ R₁` are equivalent, for the swapped
element. -/
example (ℓ : R₁ ⊗[ℝ] R₂) :
    HodgeRiemann (tensorGrading A₁ A₂) (r₁ + r₂) (tensorDeg deg₁ deg₂) ℓ ↔
      HodgeRiemann (tensorGrading A₂ A₁) (r₁ + r₂) (tensorDeg deg₂ deg₁)
        (Algebra.TensorProduct.comm ℝ R₁ R₂ ℓ) :=
  hodgeRiemann_iff_of_algEquiv _ map_comm_tensorGrading tensorDeg_comm ℓ

/-- The hard Lefschetz property is invariant under the commutativity isomorphism. -/
example (ℓ : R₁ ⊗[ℝ] R₂) :
    HardLefschetz (tensorGrading A₁ A₂) (r₁ + r₂) ℓ ↔
      HardLefschetz (tensorGrading A₂ A₁) (r₁ + r₂) (Algebra.TensorProduct.comm ℝ R₁ R₂ ℓ) :=
  hardLefschetz_iff_of_algEquiv _ map_comm_tensorGrading ℓ

/-- Rescaling the degree of a Poincaré duality algebra by `2` preserves the Hodge–Riemann
relations. -/
example (ℓ : R₁) :
    HodgeRiemann A₁ r₁ deg₁ ℓ ↔
      HodgeRiemann A₁ r₁ ((2 : ℝ) • deg₁) ((AlgEquiv.refl : R₁ ≃ₐ[ℝ] R₁) ℓ) :=
  hodgeRiemann_iff_of_algEquiv_smul AlgEquiv.refl (fun q => by ext x; simp) two_pos
    (fun _ => rfl) ℓ

/-- The dimensions of the pieces of a tensor product grading. -/
example (h₁ : IsPoincareDualityAlgebra A₁ r₁ deg₁) (h₂ : IsPoincareDualityAlgebra A₂ r₂ deg₂)
    (k : ℕ) :
    Module.finrank ℝ (tensorGrading A₁ A₂ k) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal k,
        Module.finrank ℝ (A₁ pq.1) * Module.finrank ℝ (A₂ pq.2) :=
  have := h₁.finiteDimensional
  have := h₂.finiteDimensional
  finrank_tensorGrading h₁.isInternal h₂.isInternal k
