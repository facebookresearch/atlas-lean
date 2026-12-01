/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.MultiplicationKernel

/-! Tests for `MathlibExt.AlgebraicGeometry.MultiplicationKernel`. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AbelianSchemes MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace MultiplicationKernelTest

#check @GrpObj.pullbackShearIso
#check @multiplicationKernel
#check @multiplicationKernelPointsEquiv
#check @isMonHom_multiplication

attribute [local instance] Functor.monObjObj

/-- The inverse of the shear, followed by the first projection, is the first projection. -/
example {C : Type*} [Category C] [CartesianMonoidalCategory C] [HasPullbacks C] {G H : C}
    [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    (GrpObj.pullbackShearIso f).inv ≫ fst _ _ = pullback.fst f f := by
  rw [Iso.inv_comp_eq, GrpObj.pullbackShearIso_hom_fst]

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (A : AbelianScheme (Spec (.of k)))
  (n : ℤ)

/-- Multiplication by `n` is a homomorphism of group objects, so the shear applies to it. -/
noncomputable example :
    (A.baseChange (fieldMap k K)).model ⊗ multiplicationKernel K A n ≅
      pullback ((A.baseChange (fieldMap k K)).multiplication n)
        ((A.baseChange (fieldMap k K)).multiplication n) :=
  GrpObj.pullbackShearIso _

/-- If multiplication by `n` is finite étale, so is its kernel over `Spec K`. -/
example [IsFinite ((A.baseChange (fieldMap k K)).multiplication n).left]
    [Etale ((A.baseChange (fieldMap k K)).multiplication n).left] :
    IsFinite (multiplicationKernel K A n).hom ∧ Etale (multiplicationKernel K A n).hom :=
  ⟨inferInstance, inferInstance⟩

end MultiplicationKernelTest
