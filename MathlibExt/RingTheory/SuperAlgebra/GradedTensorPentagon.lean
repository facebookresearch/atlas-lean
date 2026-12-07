/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociator
public import MathlibExt.LinearAlgebra.TensorProduct.Graded.Map
import all MathlibExt.RingTheory.SuperAlgebra.GradedTensorAssociator

/-! # The pentagon for native supercommutative graded tensors -/

public section

open scoped TensorProduct

namespace GradedTensorProduct

variable {R A B C D : Type*} [CommRing R] [Ring A] [Ring B] [Ring C] [Ring D]
variable [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
  (𝒞 : ZMod 2 → Submodule R C) (𝒟 : ZMod 2 → Submodule R D)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞] [GradedAlgebra 𝒟]

local notation "AB" => grading 𝒜 ℬ
local notation "BC" => grading ℬ 𝒞
local notation "CD" => grading 𝒞 𝒟

/-- The two paths from `(((A ⊗ B) ⊗ C) ⊗ D)` to `A ⊗ (B ⊗ (C ⊗ D))` agree.
The tensoring of an associator with an identity uses the native `map` on the graded
forward associator. The sign-law witnesses on `AB`, `BC` and `CD` are for the original
total gradings of those tensors. The equality is of the actual underlying algebra maps. -/
theorem parityAssoc_pentagon
    (hA : GradedAlgebra.IsSupercommutative 𝒜) (hB : GradedAlgebra.IsSupercommutative ℬ)
    (hC : GradedAlgebra.IsSupercommutative 𝒞) (hD : GradedAlgebra.IsSupercommutative 𝒟)
    (hAB : GradedAlgebra.IsSupercommutative AB) (hBC : GradedAlgebra.IsSupercommutative BC)
    (hCD : GradedAlgebra.IsSupercommutative CD) :
    (parityAssoc 𝒜 ℬ CD hA hB hCD).toAlgHom.comp (parityAssoc AB 𝒞 𝒟 hAB hC hD).toAlgHom =
      (map (GradedAlgHom.id R 𝒜) (parityAssocHom ℬ 𝒞 𝒟 hB hC hD)).comp
        ((parityAssoc 𝒜 BC 𝒟 hA hBC hD).toAlgHom.comp
          (map (parityAssocHom 𝒜 ℬ 𝒞 hA hB hC) (GradedAlgHom.id R 𝒟))) := by
  apply AlgHom.toLinearMap_injective
  apply hom_ext
  apply TensorProduct.ext_fourfold
  intro a b c d
  let x : (grading AB 𝒞) ᵍ⊗[R] 𝒟 := ((a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c) ᵍ⊗ₜ[R] d
  change parityAssocHom 𝒜 ℬ CD hA hB hCD (parityAssocHom AB 𝒞 𝒟 hAB hC hD x) =
    map (GradedAlgHom.id R 𝒜) (parityAssocHom ℬ 𝒞 𝒟 hB hC hD)
      (parityAssocHom 𝒜 BC 𝒟 hA hBC hD
        (map (parityAssocHom 𝒜 ℬ 𝒞 hA hB hC) (GradedAlgHom.id R 𝒟) x))
  simp only [x, map_tmul, parityAssocHom_tmul, GradedAlgHom.id_apply]

end GradedTensorProduct
