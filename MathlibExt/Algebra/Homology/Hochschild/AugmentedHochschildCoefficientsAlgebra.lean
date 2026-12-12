/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.AugmentedHochschildCoefficients

/-!
# Specialization of augmented module coefficients to the coefficient algebra

For a commutative ground ring and an algebra B, taking M = B gives the original
augmented-algebra Hochschild construction. The pulled-back action is multiplication
by the augmentation, the tensor map retains B, and the terminal complex is regular
Hochschild chains of B. These contracts use the actual integral construction.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct Simplicial

universe u v

namespace ModuleCat.Algebra.Hochschild.Symmetric.AugmentedCoefficients

variable (k : Type u) [CommRing k] (B : CommAlgCat.{max u v} k)

/-- The coefficient action for M = B is the original augmentation multiplication. -/
@[simp]
theorem coefficientAlgebra_smul (P : Over B) (a : P.left) (b : B) :
    letI : Module P.left B :=
      RationalProperShuffle.AugmentedAlgebra.coefficientModule k B B P
    a • b = P.hom.hom a * b := rfl

/-- The B-coefficient complex is the original symmetric Hochschild complex of P with B. -/
theorem complex_coefficientAlgebra (P : Over B) :
    letI : Algebra P.left B := P.hom.hom.toRingHom.toAlgebra
    letI : IsScalarTower k P.left B := inferInstance
    complex k B B P = Symmetric.chainComplex k P.left B := rfl

/-- Maps over B retain the original B coefficient and apply the algebra map to every tail. -/
theorem map_coefficientAlgebra_tprod {P Q : Over B} (f : P ⟶ Q)
    (q : ℕ) (b : B) (a : Fin q → P.left) :
    ((map k B B f).f q).hom (b ⊗ₜ[k] PiTensorProduct.tprod k a) =
      b ⊗ₜ[k] PiTensorProduct.tprod k (fun j => f.left.hom (a j)) :=
  map_tprod k B B f q b a

/-- The identity augmentation gives the original regular B-coefficient Hochschild complex. -/
@[simp]
theorem terminalComplex_coefficientAlgebra :
    terminalComplex k B B = Symmetric.chainComplex k B B := rfl

/-- The simplicial augmentation has the original B-coefficient tensor formula. -/
theorem simplicialAugmentation_coefficientAlgebra_tprod
    (P : Over ((SimplicialObject.const (CommAlgCat.{max u v} k)).obj B))
    (i : SimplexCategoryᵒᵖ) (q : ℕ) (b : B) (a : Fin q → P.left.obj i) :
    ((((simplicialAugmentation k B B P).app i).f q).hom
      (b ⊗ₜ[k] PiTensorProduct.tprod k a)) =
        b ⊗ₜ[k] PiTensorProduct.tprod k (fun j => (P.hom.app i).hom (a j)) :=
  simplicialAugmentation_tprod k B B P i q b a

end ModuleCat.Algebra.Hochschild.Symmetric.AugmentedCoefficients
