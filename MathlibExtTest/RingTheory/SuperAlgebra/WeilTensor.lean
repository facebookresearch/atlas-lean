/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.WeilTensor

noncomputable section

namespace MathlibExtTest.SuperWeilTensor

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B]
variable [Algebra R A] [Algebra R B]
variable (p : A →ₐ[R] A) (q : B →ₐ[R] B)
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]

open scoped TensorProduct

example (U : Submodule R A) (V : Submodule R B) (a : U) (b : V) :
    ((a : A) ᵍ⊗ₜ[R] (b : B) : p.parityPiece ᵍ⊗[R] q.parityPiece) ∈
      GradedTensorProduct.tensorSubmodule p q U V :=
  GradedTensorProduct.tmul_mem_tensorSubmodule p q U V a.property b.property

example (U U' : Submodule R A) (V V' : Submodule R B)
    (hU : Set.MapsTo p U' U') (hV : V.IsHomogeneous q.parityPiece) :
    GradedTensorProduct.tensorSubmodule p q U V *
      GradedTensorProduct.tensorSubmodule p q U' V' ≤
        GradedTensorProduct.tensorSubmodule p q (U * U') (V * V') :=
  GradedTensorProduct.tensorSubmodule_mul_le p q U U' V V' hU hV

example (a c : A) (b d : B) :
    (a ᵍ⊗ₜ[R] b * c ᵍ⊗ₜ[R] d : p.parityPiece ᵍ⊗[R] q.parityPiece) =
      (a * c) ᵍ⊗ₜ[R] (GradedAlgebra.proj q.parityPiece 0 b * d) +
        (a * p c) ᵍ⊗ₜ[R] (GradedAlgebra.proj q.parityPiece 1 b * d) :=
  GradedTensorProduct.tmul_mul_parity p q a c b d

example (δ : A →ₐ[R] R) (hδ : ∀ x, δ (p x) = δ x) (n : ℕ) {x : A}
    (hx : x ∈ δ.augmentationIdealFiltration n) :
    p x ∈ δ.augmentationIdealFiltration n :=
  AlgHom.augmentationIdealFiltration_parity_mem p δ hδ n hx

variable [Invertible (2 : R)]

example (δ : A →ₐ[R] R) (hδ : ∀ x, δ (p x) = δ x) (n : ℕ) :
    (δ.augmentationIdealFiltration n).IsHomogeneous p.parityPiece :=
  δ.augmentationIdealFiltration_isHomogeneous p hδ n

example (f : p.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece)
    (g : q.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece) (a : A) (b : B) :
    GradedTensorProduct.tensorAugmentation p q f g (a ᵍ⊗ₜ[R] b) = f a * g b :=
  GradedTensorProduct.tensorAugmentation_tmul p q f g a b

end MathlibExtTest.SuperWeilTensor
