/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.WeilTensor

/-! Consumers with supplied gradings, including scalar augmentation over the
integers where two is not invertible. Characteristic-two exterior constructors
are exercised in the exterior tests; the tensor's factor eigenspace gradings
remain genuine supplied hypotheses. -/

noncomputable section

open scoped TensorProduct DirectSum

namespace MathlibExtTest.SuperWeilTensor

section Generic

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B]
variable [Algebra R A] [Algebra R B]
variable (p : A →ₐ[R] A) (q : B →ₐ[R] B)
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]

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

example [Invertible (2 : R)] (δ : A →ₐ[R] R) (hδ : ∀ x, δ (p x) = δ x) (n : ℕ) :
    (δ.augmentationIdealFiltration n).IsHomogeneous p.parityPiece :=
  δ.augmentationIdealFiltration_isHomogeneous p hδ n

example (S : SuperCommAlgebra R A) (U : SuperCommAlgebra R B)
    [GradedAlgebra S.parity.parityPiece] [GradedAlgebra U.parity.parityPiece] :
    SuperCommAlgebra R (S.parity.parityPiece ᵍ⊗[R] U.parity.parityPiece) :=
  GradedTensorProduct.superCommAlgebra S U

variable [GradedAlgebra (AlgHom.id R R).parityPiece]

example (f : p.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece)
    (g : q.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece) (a : A) (b : B) :
    GradedTensorProduct.tensorAugmentation p q f g (a ᵍ⊗ₜ[R] b) = f a * g b :=
  GradedTensorProduct.tensorAugmentation_tmul p q f g a b

end Generic

section Integers

-- The grading is constructed directly: every integer is even and the odd
-- eigenspace is zero. No inverse of two is used in this decomposition.
@[instance_reducible]
private def integerParityGrading : GradedAlgebra (AlgHom.id ℤ ℤ).parityPiece := by
  let e : ℤ →ₗ[ℤ] (AlgHom.id ℤ ℤ).parityPiece 0 :=
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ).codRestrict _ (fun x ↦ by simp)
  let d := (DirectSum.lof ℤ (ZMod 2) (fun i ↦ (AlgHom.id ℤ ℤ).parityPiece i) 0).comp e
  letI : DirectSum.Decomposition (AlgHom.id ℤ ℤ).parityPiece :=
    DirectSum.Decomposition.ofLinearMap _ d (by
      apply LinearMap.ext
      intro x
      simp [d, e]) (by
      apply DirectSum.linearMap_ext
      intro i
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · apply LinearMap.ext
        intro x
        have he : e (x : ℤ) = x := Subtype.ext rfl
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        change (DirectSum.lof ℤ (ZMod 2) (fun i ↦ (AlgHom.id ℤ ℤ).parityPiece i) 0)
            (e (x : ℤ)) =
          (DirectSum.lof ℤ (ZMod 2) (fun i ↦ (AlgHom.id ℤ ℤ).parityPiece i) 0) x
        rw [he]
      · ext x
        have hx : (x : ℤ) = -(x : ℤ) :=
          ((AlgHom.id ℤ ℤ).mem_parityPiece_one x).mp x.property
        have htwo : (2 : ℤ) * (x : ℤ) = 0 := by
          simpa only [two_mul] using eq_neg_iff_add_eq_zero.mp hx
        have hzero : (x : ℤ) = 0 := (mul_eq_zero.mp htwo).resolve_left (by decide)
        have hs : x = 0 := Subtype.ext hzero
        simp [d, e, hs])
  exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }

local instance : GradedAlgebra (AlgHom.id ℤ ℤ).parityPiece := integerParityGrading

example : ¬ IsUnit (2 : ℤ) := by decide

example : GradedTensorProduct.tensorAugmentation (AlgHom.id ℤ ℤ) (AlgHom.id ℤ ℤ)
    (GradedAlgHom.id ℤ (AlgHom.id ℤ ℤ).parityPiece)
    (GradedAlgHom.id ℤ (AlgHom.id ℤ ℤ).parityPiece)
      ((3 : ℤ) ᵍ⊗ₜ[ℤ] (4 : ℤ)) = 12 := rfl

end Integers

section CharacteristicTwo

-- A nontrivial characteristic-two algebra cannot have a split identity-parity
-- eigenspace family. The zero algebra still supplies such a grading; this tests
-- that the tensor constructor itself adds no cancellation or inverse-two input.
@[instance_reducible]
private def zeroParityGrading :
    GradedAlgebra (AlgHom.id (ZMod 2) PUnit.{1}).parityPiece := by
  letI : DirectSum.Decomposition (AlgHom.id (ZMod 2) PUnit.{1}).parityPiece :=
    DirectSum.Decomposition.ofLinearMap _ 0 (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }

local instance : GradedAlgebra (AlgHom.id (ZMod 2) PUnit.{1}).parityPiece := zeroParityGrading

local instance :
    GradedAlgebra (SuperCommAlgebra.ofCommRing (ZMod 2) PUnit.{1}).parity.parityPiece := by
  change GradedAlgebra (AlgHom.id (ZMod 2) PUnit.{1}).parityPiece
  exact zeroParityGrading

example : SuperCommAlgebra (ZMod 2)
    ((AlgHom.id (ZMod 2) PUnit.{1}).parityPiece ᵍ⊗[ZMod 2]
      (AlgHom.id (ZMod 2) PUnit.{1}).parityPiece) :=
  GradedTensorProduct.superCommAlgebra (SuperCommAlgebra.ofCommRing (ZMod 2) PUnit.{1})
    (SuperCommAlgebra.ofCommRing (ZMod 2) PUnit.{1})

end CharacteristicTwo

end MathlibExtTest.SuperWeilTensor
