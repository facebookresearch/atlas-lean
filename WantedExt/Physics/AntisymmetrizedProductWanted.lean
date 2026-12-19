/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic

/-! # Antisymmetrized products and the exclusion principle -/

open scoped TensorProduct InnerProductSpace

namespace WantedExt.Physics

public noncomputable def permTensor (H : Type*) [AddCommGroup H] [Module ℂ H] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : (⨂[ℂ]^n H) →ₗ[ℂ] (⨂[ℂ]^n H) :=
  (PiTensorProduct.reindex ℂ (fun _ : Fin n => H) σ).toLinearMap

public noncomputable def antisymmetrizer (H : Type*) [AddCommGroup H] [Module ℂ H] (n : ℕ) :
    (⨂[ℂ]^n H) →ₗ[ℂ] (⨂[ℂ]^n H) :=
  ((Nat.factorial n : ℕ) : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), (((σ.sign : ℤˣ) : ℤ) : ℂ) •
    permTensor H n σ

/-- **Antisymmetrized products and the exclusion principle.** Let `H` be a complex inner product
space and `n ≥ 1`. Give the `n`-fold tensor power `⨂[ℂ]^n H` an inner product, as an
`InnerProductSpace.Core` on its canonical module structure, with
`⟪x₁⊗⋯⊗xₙ, y₁⊗⋯⊗yₙ⟫ = ∏ i, ⟪xᵢ, yᵢ⟫` on pure tensors. Permuting the tensor factors by `σ` and
averaging with signs gives the antisymmetrizer `A = (n!)⁻¹ ∑ σ, sign σ • P σ`. Then `A` is an
orthogonal projection (self-adjoint with `A² = A`), and for all one-particle states
`ψ₁, …, ψₙ`, `‖A (ψ₁⊗⋯⊗ψₙ)‖² = (n!)⁻¹ det (⟪ψᵢ, ψⱼ⟫)`. Hence the antisymmetrized product
vanishes exactly for linearly dependent states, in particular when two entries agree, and for
orthonormal states `√(n!) • A (ψ₁⊗⋯⊗ψₙ)` is a unit vector, the normalized Slater determinant.

Source: R. P. Feynman, R. B. Leighton and M. Sands, _The Feynman Lectures on Physics_, Vol. III,
Sections 4-1 and 4-7 (https://www.feynmanlectures.caltech.edu/III_04.html#Ch4-S7): exchanging two
identical fermions reverses the sign of the amplitude, so two such particles cannot be in the
same state. -/
public theorem_wanted antisymmetrized_product_norm (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (core : InnerProductSpace.Core ℂ (⨂[ℂ]^n H))
    (hn : 1 ≤ n)
    (hinner : ∀ x y : Fin n → H, core.inner (PiTensorProduct.tprod ℂ x)
      (PiTensorProduct.tprod ℂ y) = ∏ i, ⟪x i, y i⟫_ℂ) :
    letI := core.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore core.toCore
    (∀ x y : (⨂[ℂ]^n H), ⟪x, antisymmetrizer H n y⟫_ℂ = ⟪antisymmetrizer H n x, y⟫_ℂ) ∧
    (antisymmetrizer H n) ∘ₗ (antisymmetrizer H n) = antisymmetrizer H n ∧
    (∀ ψ : Fin n → H, (‖antisymmetrizer H n (PiTensorProduct.tprod ℂ ψ)‖ ^ 2 : ℂ)
      = ((Nat.factorial n : ℕ) : ℂ)⁻¹ * (Matrix.gram ℂ ψ).det) ∧
    (∀ ψ : Fin n → H, antisymmetrizer H n (PiTensorProduct.tprod ℂ ψ) = 0 ↔
      ¬ LinearIndependent ℂ ψ) ∧
    (∀ (ψ : Fin n → H) (i j : Fin n), i ≠ j → ψ i = ψ j →
      antisymmetrizer H n (PiTensorProduct.tprod ℂ ψ) = 0) ∧
    (∀ ψ : Fin n → H, Orthonormal ℂ ψ →
      ‖((Real.sqrt (Nat.factorial n : ℝ) : ℂ)) • antisymmetrizer H n (PiTensorProduct.tprod ℂ ψ)‖ =
        1)

end WantedExt.Physics
