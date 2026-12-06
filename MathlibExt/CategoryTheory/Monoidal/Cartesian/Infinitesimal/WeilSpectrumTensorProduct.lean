/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum

/-!
# Tensor products and relative spectrum presheaves

A unital algebra point of a tensor product of two external commutative `k`-algebras is
an ordered pair of points of the factors. Restriction to the factors uses the two tensor
inclusions; the inverse sends a pure tensor to the product of the two values. This
comparison is natural in the stage and in both external algebras. If the factor presheaves
are represented, their cartesian product represents the tensor spectrum, with the actual
projections induced by the tensor inclusions.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.WeilSpectrum

open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CommRingObj TensorProduct

universe u v uₖ w w' a a'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R))
  (W : Type w) [CommRing W] [Algebra k W] (V : Type w') [CommRing V] [Algebra k V]

/-- For a given external scalar map into the global sections of a commutative ring object,
points of `W ⊗[k] V` at stage `T` are equivalent to ordered pairs of points of `W` and `V`.
The forward map restricts along the tensor inclusions, and the inverse is Mathlib's tensor
lift since the two images commute in the ring of generalized elements. The algebra carrier
universes need not agree. -/
def tensorPointEquiv (T : C) : PointHom scalars (W ⊗[k] V) T ≃
    PointHom scalars W T × PointHom scalars V T := by
  letI := PolynomialLocus.scalarAlgebra R scalars T
  exact (Algebra.TensorProduct.liftEquiv (R := k) (S := k) (A := W) (B := V)
    (C := T ⟶ R)).symm.trans (Equiv.subtypeUnivEquiv (fun _ _ _ ↦ Commute.all _ _))

/-- The first component of a tensor point is precomposition with the left tensor inclusion. -/
@[simp]
theorem tensorPointEquiv_fst {T : C} (p : PointHom scalars (W ⊗[k] V) T) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    (tensorPointEquiv scalars W V T p).1 = p.comp Algebra.TensorProduct.includeLeft := rfl

/-- The second component of a tensor point is precomposition with the right tensor inclusion. -/
@[simp]
theorem tensorPointEquiv_snd {T : C} (p : PointHom scalars (W ⊗[k] V) T) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    (tensorPointEquiv scalars W V T p).2 = p.comp Algebra.TensorProduct.includeRight := rfl

/-- Reassembling an ordered pair of points sends `x ⊗ₜ y` to the product of the first point's
value on `x` and the second point's value on `y`. -/
@[simp]
theorem tensorPointEquiv_symm_tmul {T : C} (p : PointHom scalars W T × PointHom scalars V T)
    (x : W) (y : V) :
    (tensorPointEquiv scalars W V T).symm p (x ⊗ₜ[k] y) = p.1 x * p.2 y := rfl

/-- The pointwise product of the two relative spectrum presheaves: at each stage its value
is the literal ordered pair of points, and restriction acts on each component. The value
universe is the maximum of those of the two presheaves. -/
@[reducible]
def pointPairPresheaf : Cᵒᵖ ⥤ Type (max v w w') where
  obj T := PointHom scalars W T.unop × PointHom scalars V T.unop
  map f := TypeCat.ofHom (fun p ↦ ((presheaf scalars W).map f p.1, (presheaf scalars V).map f p.2))
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro p
    let := PolynomialLocus.scalarAlgebra R scalars T.unop
    apply Prod.ext <;> exact AlgHom.ext (fun _ ↦ Category.id_comp _)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    change ((presheaf scalars W).map (f ≫ g) p.1, (presheaf scalars V).map (f ≫ g) p.2) =
      ((presheaf scalars W).map g ((presheaf scalars W).map f p.1),
        (presheaf scalars V).map g ((presheaf scalars V).map f p.2))
    rw [Functor.map_comp, Functor.map_comp]
    rfl

/-- Restricting a tensor point in the stage restricts its two components separately. This is the
naturality of `tensorPointEquiv` in the base category, with the literal pointwise product. -/
theorem tensorPointEquiv_restrict {S T : C} (q : S ⟶ T)
    (p : PointHom scalars (W ⊗[k] V) T) :
    tensorPointEquiv scalars W V S ((presheaf scalars (W ⊗[k] V)).map q.op p) =
      (pointPairPresheaf scalars W V).map q.op (tensorPointEquiv scalars W V T p) := by
  let := PolynomialLocus.scalarAlgebra R scalars S
  let := PolynomialLocus.scalarAlgebra R scalars T
  apply Prod.ext <;> exact AlgHom.ext (fun _ ↦ rfl)

/-- The natural isomorphism from the tensor spectrum presheaf to the ordered pair presheaf.
Its forward and inverse components are the two maps of `tensorPointEquiv`. -/
def tensorPresheafIso : presheaf scalars (W ⊗[k] V) ≅ pointPairPresheaf scalars W V :=
  NatIso.ofComponents (fun T ↦ (tensorPointEquiv scalars W V T.unop).toIso) (fun f ↦ by
    apply ConcreteCategory.hom_ext
    intro p
    exact tensorPointEquiv_restrict scalars W V f.unop p)

/-- Naturality of the comparison in both external algebras. Precomposition by the tensor
of `f : A →ₐ[k] W` and `g : B →ₐ[k] V` becomes precomposition by `f` and `g` in the two
components. The carrier universes of `A` and `B` are independent of those of `W` and `V`. -/
theorem tensorPointEquiv_comp_tensorMap {A : Type a} [CommRing A] [Algebra k A]
    {B : Type a'} [CommRing B] [Algebra k B] (f : A →ₐ[k] W) (g : B →ₐ[k] V) {T : C}
    (p : PointHom scalars (W ⊗[k] V) T) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    tensorPointEquiv scalars A B T (p.comp (Algebra.TensorProduct.map f g)) =
      ((tensorPointEquiv scalars W V T p).1.comp f,
        (tensorPointEquiv scalars W V T p).2.comp g) := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  apply Prod.ext
  · simp only [tensorPointEquiv_fst, AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft]
  · simp only [tensorPointEquiv_snd, AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeRight]

variable {scalars W V} {X Y Z : C}

/-- When `X` and `Y` represent the factor spectra, their chosen cartesian product `X ⊗ Y`
represents the relative spectrum of `W ⊗[k] V`. A morphism into the product is classified by
its two projections followed by the tensor lift of the two classified algebra points. -/
def tensorRepresentableBy (eW : (presheaf scalars W).RepresentableBy X)
    (eV : (presheaf scalars V).RepresentableBy Y) :
    (presheaf scalars (W ⊗[k] V)).RepresentableBy (X ⊗ Y) := by
  let pair : (pointPairPresheaf scalars W V).RepresentableBy (X ⊗ Y) :=
    { homEquiv := homEquivToProd.trans (eW.homEquiv.prodCongr eV.homEquiv)
      homEquiv_comp q z := by
        apply Prod.ext
        · change eW.homEquiv ((q ≫ z) ≫ fst X Y) = (presheaf scalars W).map q.op
            (eW.homEquiv (z ≫ fst X Y))
          rw [Category.assoc, eW.homEquiv_comp]
        · change eV.homEquiv ((q ≫ z) ≫ snd X Y) = (presheaf scalars V).map q.op
            (eV.homEquiv (z ≫ snd X Y))
          rw [Category.assoc, eV.homEquiv_comp] }
  exact pair.ofIso (tensorPresheafIso scalars W V).symm

/-- Under the tensor representation, reading the two factor points of a generalized element
is the same as projecting the element to the two representing objects and classifying each. -/
@[simp]
theorem tensorPointEquiv_homEquiv (eW : (presheaf scalars W).RepresentableBy X)
    (eV : (presheaf scalars V).RepresentableBy Y) {T : C} (z : T ⟶ X ⊗ Y) :
    tensorPointEquiv scalars W V T ((tensorRepresentableBy eW eV).homEquiv z) =
      (eW.homEquiv (z ≫ fst X Y), eV.homEquiv (z ≫ snd X Y)) :=
  (tensorPointEquiv scalars W V T).apply_symm_apply _

/-- The inverse of the tensor representation is the cartesian pairing of the two inverse
factor representations. -/
theorem tensorRepresentableBy_symm_apply (eW : (presheaf scalars W).RepresentableBy X)
    (eV : (presheaf scalars V).RepresentableBy Y) {T : C} (p : PointHom scalars (W ⊗[k] V) T) :
    (tensorRepresentableBy eW eV).homEquiv.symm p =
      lift (eW.homEquiv.symm (tensorPointEquiv scalars W V T p).1)
        (eV.homEquiv.symm (tensorPointEquiv scalars W V T p).2) := rfl

/-- Any other representation of the tensor spectrum is canonically isomorphic to the
cartesian product of the factor representations, by their common presheaf. -/
def tensorIsoProduct (eW : (presheaf scalars W).RepresentableBy X)
    (eV : (presheaf scalars V).RepresentableBy Y)
    (e : (presheaf scalars (W ⊗[k] V)).RepresentableBy Z) : Z ≅ X ⊗ Y :=
  e.uniqueUpToIso (tensorRepresentableBy eW eV)

/-- The first projection of the comparison is the spectrum map of the left tensor inclusion. -/
@[reassoc (attr := simp)]
theorem tensorIsoProduct_hom_fst (eW : (presheaf scalars W).RepresentableBy X)
    (eV : (presheaf scalars V).RepresentableBy Y)
    (e : (presheaf scalars (W ⊗[k] V)).RepresentableBy Z) :
    (tensorIsoProduct eW eV e).hom ≫ fst X Y = map e eW Algebra.TensorProduct.includeLeft := by
  let := PolynomialLocus.scalarAlgebra R scalars Z
  let eP := tensorRepresentableBy eW eV
  let i : Z ≅ X ⊗ Y := e.uniqueUpToIso eP
  apply (eq_map_iff e eW _ _).2
  have h : eP.homEquiv i.hom = e.homEquiv (𝟙 Z) := by
    simpa only [Category.id_comp] using homEquiv_comp_uniqueUpToIso e eP (𝟙 Z)
  have hPoint := congrArg _root_.Prod.fst (tensorPointEquiv_homEquiv eW eV i.hom)
  exact hPoint.symm.trans ((congrArg (fun p ↦ (tensorPointEquiv scalars W V Z p).1) h).trans
    (tensorPointEquiv_fst scalars W V (e.homEquiv (𝟙 Z))))

/-- The second projection of the comparison is the spectrum map of the right tensor inclusion. -/
@[reassoc (attr := simp)]
theorem tensorIsoProduct_hom_snd (eW : (presheaf scalars W).RepresentableBy X)
    (eV : (presheaf scalars V).RepresentableBy Y)
    (e : (presheaf scalars (W ⊗[k] V)).RepresentableBy Z) :
    (tensorIsoProduct eW eV e).hom ≫ snd X Y = map e eV Algebra.TensorProduct.includeRight := by
  let := PolynomialLocus.scalarAlgebra R scalars Z
  let eP := tensorRepresentableBy eW eV
  let i : Z ≅ X ⊗ Y := e.uniqueUpToIso eP
  apply (eq_map_iff e eV _ _).2
  have h : eP.homEquiv i.hom = e.homEquiv (𝟙 Z) := by
    simpa only [Category.id_comp] using homEquiv_comp_uniqueUpToIso e eP (𝟙 Z)
  have hPoint := congrArg _root_.Prod.snd (tensorPointEquiv_homEquiv eW eV i.hom)
  exact hPoint.symm.trans ((congrArg (fun p ↦ (tensorPointEquiv scalars W V Z p).2) h).trans
    (tensorPointEquiv_snd scalars W V (e.homEquiv (𝟙 Z))))

end CategoryTheory.WeilSpectrum
