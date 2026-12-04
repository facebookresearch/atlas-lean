/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.Graded.Map
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import MathlibExt.RingTheory.SuperAlgebra.GradedTensor
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum

/-! The graded tensor product of graded algebra maps: its pure-tensor formula, identity and
composition laws for arbitrary gradings; for arbitrary `ZMod 2` gradings, tensor parity as the
tensor of the grade involutions; and, over `ℚ`, the tensor of the parity maps of two exterior
algebras with their eigenspace gradings, which squares to the identity. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.GradedTensorMap

section Generic

variable {R ι A A' A'' B B' B'' : Type*} [CommSemiring ι] [DecidableEq ι]
variable [Module ι (Additive ℤˣ)] [CommRing R]
variable [Ring A] [Ring A'] [Ring A''] [Ring B] [Ring B'] [Ring B'']
variable [Algebra R A] [Algebra R A'] [Algebra R A''] [Algebra R B] [Algebra R B'] [Algebra R B'']
variable {𝒜 : ι → Submodule R A} {𝒜' : ι → Submodule R A'} {𝒜'' : ι → Submodule R A''}
variable {ℬ : ι → Submodule R B} {ℬ' : ι → Submodule R B'} {ℬ'' : ι → Submodule R B''}
variable [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [GradedAlgebra 𝒜'']
variable [GradedAlgebra ℬ] [GradedAlgebra ℬ'] [GradedAlgebra ℬ'']

example (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') (a : A) (b : B) :
    GradedTensorProduct.map f g (a ᵍ⊗ₜ[R] b) = f a ᵍ⊗ₜ[R] g b :=
  GradedTensorProduct.map_tmul f g a b

example : GradedTensorProduct.map (GradedAlgHom.id R 𝒜) (GradedAlgHom.id R ℬ) =
    AlgHom.id R (𝒜 ᵍ⊗[R] ℬ) :=
  GradedTensorProduct.map_id

example (f' : 𝒜' →ₐᵍ[R] 𝒜'') (f : 𝒜 →ₐᵍ[R] 𝒜') (g' : ℬ' →ₐᵍ[R] ℬ'') (g : ℬ →ₐᵍ[R] ℬ') :
    GradedTensorProduct.map (f'.comp f) (g'.comp g) =
      (GradedTensorProduct.map f' g').comp (GradedTensorProduct.map f g) :=
  GradedTensorProduct.map_comp f' f g' g

end Generic

section Parity

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

-- For arbitrary native `ZMod 2` gradings, in every characteristic, tensor parity is the graded
-- tensor product of the two grade involutions.
example : GradedTensorProduct.map (GradedAlgebra.gradeInvolutionHom 𝒜)
    (GradedAlgebra.gradeInvolutionHom ℬ) = GradedTensorProduct.parity 𝒜 ℬ := by
  apply GradedTensorProduct.algHom_ext
  · refine AlgHom.ext fun a ↦ ?_
    change GradedTensorProduct.map _ _ (a ᵍ⊗ₜ[R] 1) = GradedTensorProduct.parity 𝒜 ℬ (a ᵍ⊗ₜ[R] 1)
    rw [GradedTensorProduct.map_tmul, GradedTensorProduct.parity_tmul]
    rfl
  · refine AlgHom.ext fun b ↦ ?_
    change GradedTensorProduct.map _ _ (1 ᵍ⊗ₜ[R] b) = GradedTensorProduct.parity 𝒜 ℬ (1 ᵍ⊗ₜ[R] b)
    rw [GradedTensorProduct.map_tmul, GradedTensorProduct.parity_tmul]
    rfl

end Parity

section Exterior

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

abbrev E (n : ℕ) := ExteriorAlgebra ℚ (Fin n → ℚ)

abbrev P (n : ℕ) : E n →ₐ[ℚ] E n := CliffordAlgebra.involute

/-- The grade involution as a graded map of its own parity eigenspace grading. -/
abbrev Pg (n : ℕ) : (P n).parityPiece →ₐᵍ[ℚ] (P n).parityPiece :=
  AlgHom.toParityGradedHom _ _ (P n) fun _ ↦ rfl

-- The tensor of the two grade involutions is the factorwise tensor parity.
example : GradedTensorProduct.map (Pg 1) (Pg 2) =
    GradedTensorProduct.parity (P 1).parityPiece (P 2).parityPiece := by
  apply GradedTensorProduct.algHom_ext
  · refine AlgHom.ext fun a ↦ ?_
    change GradedTensorProduct.map (Pg 1) (Pg 2) (a ᵍ⊗ₜ[ℚ] 1) =
      GradedTensorProduct.parity (P 1).parityPiece (P 2).parityPiece (a ᵍ⊗ₜ[ℚ] 1)
    rw [GradedTensorProduct.map_tmul, GradedTensorProduct.parity_tmul_of_eigenspace]
    rfl
  · refine AlgHom.ext fun b ↦ ?_
    change GradedTensorProduct.map (Pg 1) (Pg 2) (1 ᵍ⊗ₜ[ℚ] b) =
      GradedTensorProduct.parity (P 1).parityPiece (P 2).parityPiece (1 ᵍ⊗ₜ[ℚ] b)
    rw [GradedTensorProduct.map_tmul, GradedTensorProduct.parity_tmul_of_eigenspace]
    rfl

lemma Pg_comp_Pg (n : ℕ) : (Pg n).comp (Pg n) = GradedAlgHom.id ℚ (P n).parityPiece :=
  GradedAlgHom.ext fun x ↦ CliffordAlgebra.involute_involute x

-- Composition and identity laws show that the tensor parity squares to the identity.
example : (GradedTensorProduct.map (Pg 1) (Pg 2)).comp (GradedTensorProduct.map (Pg 1) (Pg 2)) =
    AlgHom.id ℚ ((P 1).parityPiece ᵍ⊗[ℚ] (P 2).parityPiece) := by
  rw [← GradedTensorProduct.map_comp, Pg_comp_Pg, Pg_comp_Pg, GradedTensorProduct.map_id]

-- On a pure tensor of generators, the involution of one factor alone changes the sign.
example (m : Fin 1 → ℚ) (m' : Fin 2 → ℚ) :
    GradedTensorProduct.map (Pg 1) (GradedAlgHom.id ℚ (P 2).parityPiece)
        (ExteriorAlgebra.ι ℚ m ᵍ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ m') =
      -(ExteriorAlgebra.ι ℚ m ᵍ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ m' :
        (P 1).parityPiece ᵍ⊗[ℚ] (P 2).parityPiece) := by
  rw [GradedTensorProduct.map_tmul]
  change CliffordAlgebra.involute (ExteriorAlgebra.ι ℚ m) ᵍ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ m' = _
  rw [CliffordAlgebra.involute_ι]
  simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul]

end Exterior

end MathlibExtTest.GradedTensorMap
