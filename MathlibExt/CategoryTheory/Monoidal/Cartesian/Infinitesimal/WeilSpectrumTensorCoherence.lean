/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTensorProduct

/-!
# Associativity and symmetry of the relative tensor spectrum comparison

Splitting a point of a triple tensor product into its three ordered factor points is
compatible with the algebra tensor associator and the reassociation of ordered pairs.
Splitting a point after precomposition with the tensor commutor swaps the two factor
points. These are equalities of natural isomorphisms of relative spectrum presheaves.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.WeilSpectrum

open MonoidalCategory Opposite
open scoped CommRingObj TensorProduct

universe u v uₖ a b c

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R))
  (A : Type a) [CommRing A] [Algebra k A] (B : Type b) [CommRing B] [Algebra k B]

section Associativity

variable (E : Type c) [CommRing E] [Algebra k E]

/-- The presheaf of three ordered spectrum points, grouped as `A × (B × E)` in the point
sets. Its restriction maps are the three restrictions in the factor presheaves. -/
@[reducible]
def pointTriplePresheaf : Cᵒᵖ ⥤ Type (max v a b c) where
  obj T := PointHom scalars A T.unop × (pointPairPresheaf scalars B E).obj T
  map q := TypeCat.ofHom fun p ↦
    ((presheaf scalars A).map q p.1, (pointPairPresheaf scalars B E).map q p.2)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Prod.ext (congrArg (fun f ↦ f p.1) ((presheaf scalars A).map_id T))
      (congrArg (fun f ↦ f p.2) ((pointPairPresheaf scalars B E).map_id T))
  map_comp q q' := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Prod.ext (congrArg (fun f ↦ f p.1) ((presheaf scalars A).map_comp q q'))
      (congrArg (fun f ↦ f p.2) ((pointPairPresheaf scalars B E).map_comp q q'))

/-- Split a point of the left-associated tensor spectrum by first restricting to `A ⊗ B`
and `E`, then to `A` and `B`, and then reassociate the ordered pair by `Equiv.prodAssoc`.
The resulting comparison is natural in the parameter stage. -/
def tensorTripleLeftIso : presheaf scalars ((A ⊗[k] B) ⊗[k] E) ≅
    pointTriplePresheaf scalars A B E :=
  NatIso.ofComponents (fun T ↦
    (((tensorPresheafIso scalars (A ⊗[k] B) E).app T).toEquiv.trans
      ((((tensorPresheafIso scalars A B).app T).toEquiv.prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))).toIso) (fun q ↦ by
    apply ConcreteCategory.hom_ext
    intro p
    rfl)

/-- Split a point of the right-associated tensor spectrum by first restricting to `A` and
`B ⊗ E`, then to `B` and `E`. The comparison is natural in the parameter stage. -/
def tensorTripleRightIso : presheaf scalars (A ⊗[k] (B ⊗[k] E)) ≅
    pointTriplePresheaf scalars A B E :=
  NatIso.ofComponents (fun T ↦
    (((tensorPresheafIso scalars A (B ⊗[k] E)).app T).toEquiv.trans
      ((Equiv.refl _).prodCongr ((tensorPresheafIso scalars B E).app T).toEquiv)).toIso)
    (fun q ↦ by
      apply ConcreteCategory.hom_ext
      intro p
      rfl)

/-- The spectrum isomorphism induced contravariantly by the native algebra tensor associator.
Its forward map precomposes points of `A ⊗ (B ⊗ E)` by the algebra associator. -/
def tensorAssocPresheafIso : presheaf scalars (A ⊗[k] (B ⊗[k] E)) ≅
    presheaf scalars ((A ⊗[k] B) ⊗[k] E) :=
  (presheafFunctor scalars).mapIso
    (CommAlgCat.isoMk (Algebra.TensorProduct.assoc k k k A B E)).op

/-- Associativity of the relative tensor spectrum comparison. Precomposing by the algebra
associator and taking the left-associated route (including ordered-pair reassociation) is
exactly the right-associated route, as a natural isomorphism. Both routes use the actual
restrictions to the three tensor factors. -/
theorem tensorPresheafIso_assoc :
    tensorAssocPresheafIso scalars A B E ≪≫ tensorTripleLeftIso scalars A B E =
      tensorTripleRightIso scalars A B E := by
  apply Iso.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  let := PolynomialLocus.scalarAlgebra R scalars T.unop
  exact Prod.ext (AlgHom.ext fun _ ↦ rfl)
    (Prod.ext (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun _ ↦ rfl))

end Associativity

/-- Swapping an ordered pair of relative spectrum points defines a natural isomorphism of
the point-pair presheaves, with component `Equiv.prodComm`. -/
def pointPairSwapIso : pointPairPresheaf scalars A B ≅ pointPairPresheaf scalars B A :=
  NatIso.ofComponents (fun _ ↦ (Equiv.prodComm _ _).toIso) (fun _ ↦ by
    apply ConcreteCategory.hom_ext
    intro p
    rfl)

/-- The spectrum isomorphism induced contravariantly by the native tensor commutor from
`B ⊗ A` to `A ⊗ B`. Its forward map precomposes a point by that commutor. -/
def tensorCommPresheafIso : presheaf scalars (A ⊗[k] B) ≅ presheaf scalars (B ⊗[k] A) :=
  (presheafFunctor scalars).mapIso (CommAlgCat.isoMk (Algebra.TensorProduct.comm k B A)).op

/-- Symmetry of the relative tensor spectrum comparison. Precomposition by the tensor
commutor followed by splitting into points of `B` and `A` is exactly splitting into points
of `A` and `B` and swapping the ordered pair, as a natural isomorphism. -/
theorem tensorPresheafIso_comm :
    tensorCommPresheafIso scalars A B ≪≫ tensorPresheafIso scalars B A =
      tensorPresheafIso scalars A B ≪≫ pointPairSwapIso scalars A B := by
  apply Iso.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  let := PolynomialLocus.scalarAlgebra R scalars T.unop
  exact Prod.ext (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun _ ↦ rfl)

end CategoryTheory.WeilSpectrum
