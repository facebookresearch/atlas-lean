/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Prod
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTensorProduct

/-!
# Units for relative tensor-spectrum comparisons

The spectrum of the base algebra has just its scalar point at every parameter. Splitting
points of `k ⊗[k] A` or `A ⊗[k] k` and forgetting the base point agrees with precomposition
by the corresponding inverse algebra tensor unitor. These are two equalities of natural
isomorphisms. Lifting the value universe keeps the base and algebra universes independent.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.WeilSpectrum

open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CommRingObj TensorProduct

universe u v uₖ a

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R)) (A : Type a) [CommRing A] [Algebra k A]

/-- Forget the left base-algebra point, retaining the `A`-point in the lifted value universe.
The inverse inserts the scalar point classified by `T ⟶ 𝟙_ C` at each stage `T`. -/
def pointPairLeftUnitIso : pointPairPresheaf scalars k A ≅
    presheaf scalars A ⋙ uliftFunctor.{uₖ} :=
  NatIso.ofComponents (fun T ↦ by
    letI : Unique (PointHom scalars k T.unop) :=
      ⟨⟨(unitRepresentableBy scalars).homEquiv (toUnit T.unop)⟩,
        fun _ ↦ Subsingleton.elim _ _⟩
    exact ((Equiv.uniqueProd (PointHom scalars A T.unop) (PointHom scalars k T.unop)).trans
      Equiv.ulift.symm).toIso) (fun _ ↦ by
    apply ConcreteCategory.hom_ext
    intro p
    rfl)

/-- Forget the right base-algebra point, retaining the `A`-point in the lifted value universe.
The inverse inserts the scalar point classified by `T ⟶ 𝟙_ C` at each stage `T`. -/
def pointPairRightUnitIso : pointPairPresheaf scalars A k ≅
    presheaf scalars A ⋙ uliftFunctor.{uₖ} :=
  NatIso.ofComponents (fun T ↦ by
    letI : Unique (PointHom scalars k T.unop) :=
      ⟨⟨(unitRepresentableBy scalars).homEquiv (toUnit T.unop)⟩,
        fun _ ↦ Subsingleton.elim _ _⟩
    exact ((Equiv.prodUnique (PointHom scalars A T.unop) (PointHom scalars k T.unop)).trans
      Equiv.ulift.symm).toIso) (fun _ ↦ by
    apply ConcreteCategory.hom_ext
    intro p
    rfl)

/-- The spectrum comparison from `k ⊗[k] A` to `A` induced by the native left tensor identity
`Algebra.TensorProduct.lid`. On stage points, the forward map precomposes by its inverse;
the inverse map precomposes by `lid` itself. The target presheaf is universe-lifted. -/
def tensorLeftUnitPresheafIso : presheaf scalars (k ⊗[k] A) ≅
    presheaf scalars A ⋙ uliftFunctor.{uₖ} :=
  NatIso.ofComponents (fun T ↦ by
    letI := PolynomialLocus.scalarAlgebra R scalars T.unop
    exact (((Algebra.TensorProduct.lid k A).arrowCongr
      (AlgEquiv.refl : (T.unop ⟶ R) ≃ₐ[k] (T.unop ⟶ R))).trans Equiv.ulift.symm).toIso)
    (fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro p
      rfl)

/-- The spectrum comparison from `A ⊗[k] k` to `A` induced by the native right tensor identity
`Algebra.TensorProduct.rid`. On stage points, the forward map precomposes by its inverse;
the inverse map precomposes by `rid` itself. The target presheaf is universe-lifted. -/
def tensorRightUnitPresheafIso : presheaf scalars (A ⊗[k] k) ≅
    presheaf scalars A ⋙ uliftFunctor.{uₖ} :=
  NatIso.ofComponents (fun T ↦ by
    letI := PolynomialLocus.scalarAlgebra R scalars T.unop
    exact (((Algebra.TensorProduct.rid k k A).arrowCongr
      (AlgEquiv.refl : (T.unop ⟶ R) ≃ₐ[k] (T.unop ⟶ R))).trans Equiv.ulift.symm).toIso)
    (fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro p
      rfl)

/-- The left unit equality of relative spectrum comparisons: splitting the tensor point and
forgetting the base point agrees with restriction along the inverse native left unitor.
The equality is of natural isomorphisms, in both directions and at arbitrary stages. -/
theorem tensorPresheafIso_leftUnit :
    tensorPresheafIso scalars k A ≪≫ pointPairLeftUnitIso scalars A =
      tensorLeftUnitPresheafIso scalars A := by
  apply Iso.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  let := PolynomialLocus.scalarAlgebra R scalars T.unop
  change ULift.up (tensorPointEquiv scalars k A T.unop p).2 =
    ULift.up (p.comp (Algebra.TensorProduct.lid k A).symm.toAlgHom)
  apply congrArg ULift.up
  rw [tensorPointEquiv_snd]
  exact AlgHom.ext fun x ↦ by
    change p (1 ⊗ₜ[k] x) = p ((Algebra.TensorProduct.lid k A).symm x)
    rw [Algebra.TensorProduct.lid_symm_apply]

/-- The right unit equality of relative spectrum comparisons: splitting the tensor point and
forgetting the base point agrees with restriction along the inverse native right unitor.
The equality is of natural isomorphisms, in both directions and at arbitrary stages. -/
theorem tensorPresheafIso_rightUnit :
    tensorPresheafIso scalars A k ≪≫ pointPairRightUnitIso scalars A =
      tensorRightUnitPresheafIso scalars A := by
  apply Iso.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  let := PolynomialLocus.scalarAlgebra R scalars T.unop
  change ULift.up (tensorPointEquiv scalars A k T.unop p).1 =
    ULift.up (p.comp (Algebra.TensorProduct.rid k k A).symm.toAlgHom)
  apply congrArg ULift.up
  rw [tensorPointEquiv_fst]
  exact AlgHom.ext fun x ↦ by
    change p (x ⊗ₜ[k] 1) = p ((Algebra.TensorProduct.rid k k A).symm x)
    rw [Algebra.TensorProduct.rid_symm_apply]

end CategoryTheory.WeilSpectrum
