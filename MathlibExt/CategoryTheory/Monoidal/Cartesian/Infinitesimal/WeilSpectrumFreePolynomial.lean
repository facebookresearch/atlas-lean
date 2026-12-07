/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum

/-!
# Relative spectra of free polynomial algebras

The relative spectrum of the external polynomial algebra in a family of variables is
represented by the product indexed by that family. The morphism induced by a substitution
is the polynomial tuple map for the images of the generators.
-/

@[expose] public noncomputable section

namespace CategoryTheory.WeilSpectrum

open MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped CommRingObj RingObj

universe u v uK uI uJ

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uK} [CommRing k] (scalars : k →+* (𝟙_ C ⟶ R))
  (I : Type uI) [HasProduct (fun _ : I ↦ R)]

/-- The product of copies of `R` indexed by `I` represents the relative spectrum of
`MvPolynomial I k`. The bijection evaluates at the coordinates and reconstructs a tuple
by lifting the images of the variables into the product. -/
def mvPolynomialRepresentableBy :
    (presheaf scalars (MvPolynomial I k)).RepresentableBy (∏ᶜ fun _ : I ↦ R) where
  homEquiv {T} := by
    letI := PolynomialLocus.scalarAlgebra R scalars T
    exact
      { toFun x := MvPolynomial.aeval (fun i ↦ x ≫ Pi.π (fun _ : I ↦ R) i)
        invFun g := Pi.lift (fun i ↦ g (MvPolynomial.X i))
        left_inv x := Pi.hom_ext _ _ (fun i ↦ by
          rw [Pi.lift_comp_π, MvPolynomial.aeval_X])
        right_inv g := MvPolynomial.algHom_ext (fun i ↦ by
          rw [MvPolynomial.aeval_X, Pi.lift_comp_π]) }
  homEquiv_comp {S T} q x := by
    let := PolynomialLocus.scalarAlgebra R scalars S
    let := PolynomialLocus.scalarAlgebra R scalars T
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.aeval (fun j ↦ (q ≫ x) ≫ Pi.π (fun _ : I ↦ R) j) (MvPolynomial.X i) =
      q ≫ MvPolynomial.aeval (fun j ↦ x ≫ Pi.π (fun _ : I ↦ R) j) (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X, Category.assoc]

/-- The algebra point represented by a tuple sends each variable to its actual product
coordinate. -/
@[simp]
theorem mvPolynomial_homEquiv_X {T : C} (x : T ⟶ ∏ᶜ fun _ : I ↦ R) (i : I) :
    ((mvPolynomialRepresentableBy scalars I).homEquiv x : PointHom scalars (MvPolynomial I k) T)
        (MvPolynomial.X i) = x ≫ Pi.π (fun _ : I ↦ R) i := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  exact MvPolynomial.aeval_X _ i

/-- The inverse representation has the images of the variables as its product coordinates. -/
@[reassoc (attr := simp)]
theorem mvPolynomial_homEquiv_symm_π {T : C} (g : PointHom scalars (MvPolynomial I k) T) (i : I) :
    (mvPolynomialRepresentableBy scalars I).homEquiv.symm g ≫ Pi.π (fun _ : I ↦ R) i =
      g (MvPolynomial.X i) :=
  Pi.lift_comp_π _ i

variable {J : Type uJ} [HasProduct (fun _ : J ↦ R)]

/-- The spectrum map of a polynomial algebra homomorphism is the native polynomial tuple map:
its output expression at each label is the image of that generator. -/
theorem map_mvPolynomial_eq_tupleMap (f : MvPolynomial I k →ₐ[k] MvPolynomial J k) :
    map (mvPolynomialRepresentableBy scalars J) (mvPolynomialRepresentableBy scalars I) f =
      PolynomialLocus.tupleMap R scalars (fun i ↦ f (MvPolynomial.X i)) := by
  let := PolynomialLocus.scalarAlgebra R scalars (∏ᶜ fun _ : J ↦ R)
  refine Pi.hom_ext _ _ (fun i ↦ ?_)
  rw [map, mvPolynomial_homEquiv_symm_π, PolynomialLocus.tupleMap, Pi.lift_comp_π]
  change MvPolynomial.aeval (fun j ↦ 𝟙 _ ≫ Pi.π (fun _ : J ↦ R) j) (f (MvPolynomial.X i)) = _
  simp only [Category.id_comp, PolynomialLocus.eval]

end CategoryTheory.WeilSpectrum
