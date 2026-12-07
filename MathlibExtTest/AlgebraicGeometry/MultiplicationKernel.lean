/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.MultiplicationKernel
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.GrpKernelPair

/-! Tests for `MathlibExt.AlgebraicGeometry.MultiplicationKernel`. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AbelianSchemes MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace MultiplicationKernelTest

#check @multiplicationKernel
#check @multiplicationKernelPointsEquiv
#check @isMonHom_multiplication

attribute [local instance] Functor.monObjObj

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (A : AbelianScheme (Spec (.of k)))
  (n : ℤ)

local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (pt)) n

/-- The `n`-torsion point given by a `K`-point `p` of `A[n]` has underlying point
`p ≫ pullback.fst`. -/
example (p : 𝟙_ (Over (Spec (.of K))) ⟶ multiplicationKernel K A n) :
    Additive.toMul (multiplicationKernelPointsEquiv K A n p).1 = p ≫ pullback.fst _ _ := by
  simp

/-- The `K`-point of `A[n]` given by an `n`-torsion point `a` projects to `a`. -/
example (a : A_[n]) :
    (multiplicationKernelPointsEquiv K A n).symm a ≫ pullback.fst _ _ = Additive.toMul a.1 := by
  simp

/-- Multiplication by `n` is a homomorphism of group objects and `A[n]` is its identity fibre, so
the kernel pair isomorphism applies to it. -/
noncomputable example :
    (A.baseChange (fieldMap k K)).model ⊗ multiplicationKernel K A n ≅
      pullback ((A.baseChange (fieldMap k K)).multiplication n)
        ((A.baseChange (fieldMap k K)).multiplication n) :=
  Grp.kernelPairIso (Grp.ofHom ((A.baseChange (fieldMap k K)).multiplication n))

/-- On `A_K ⊗ A[n]`, the second leg of the kernel pair isomorphism is the first projection. -/
example :
    (Grp.kernelPairIso (Grp.ofHom ((A.baseChange (fieldMap k K)).multiplication n))).hom ≫
        pullback.snd _ _ =
      fst (A.baseChange (fieldMap k K)).model (multiplicationKernel K A n) :=
  Grp.kernelPairIso_hom_snd _

/-- On `A_K ⊗ A[n]`, the first leg of the kernel pair isomorphism is the product `(g, x) ↦ g x`. -/
example :
    (Grp.kernelPairIso (Grp.ofHom ((A.baseChange (fieldMap k K)).multiplication n))).hom ≫
        pullback.fst _ _ =
      fst (A.baseChange (fieldMap k K)).model (multiplicationKernel K A n) *
        (snd _ _ ≫ pullback.fst _ _) :=
  Grp.kernelPairIso_hom_fst _

/-- If multiplication by `n` is finite étale, so is its kernel over `Spec K`. -/
example [IsFinite ((A.baseChange (fieldMap k K)).multiplication n).left]
    [Etale ((A.baseChange (fieldMap k K)).multiplication n).left] :
    IsFinite (multiplicationKernel K A n).hom ∧ Etale (multiplicationKernel K A n).hom :=
  ⟨inferInstance, inferInstance⟩

end MultiplicationKernelTest
