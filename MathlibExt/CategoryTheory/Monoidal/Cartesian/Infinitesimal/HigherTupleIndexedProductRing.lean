/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap

/-!
# Higher infinitesimal tuples of indexed product rings

For a supplied limiting fan of carrier maps that are ring morphisms, the word equations
are detected in the factors. The comparison uses the chosen product of the factor loci.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {ι : Type w} (k n : ℕ) {P : CommRingObjCat C} {R : ι → CommRingObjCat C}
  (p : ∀ a, P ⟶ R a) (h : IsLimit (Fan.mk P.X (fun a ↦ (p a).hom)))

include h in
/-- A word vanishes in the product ring exactly when it vanishes after each ring projection. -/
theorem indexedProductRing_monomial_eq_zero_iff {T : C} (x : Fin n → (T ⟶ P.X))
    (word : Fin (k + 1) → Fin n) : (∏ j, x (word j)) = 0 ↔
      ∀ a, (∏ j, x (word j) ≫ (p a).hom) = 0 := by
  let project (a : ι) := ((yonedaCommRing.map (p a)).app (op T)).hom
  have hproject (a : ι) : project a (∏ j, x (word j)) = ∏ j, x (word j) ≫ (p a).hom :=
    map_prod (project a) _ _
  constructor
  · intro he a
    exact (hproject a).symm.trans ((congrArg (project a) he).trans (map_zero (project a)))
  · intro he
    apply Fan.IsLimit.hom_ext h
    intro a
    exact (hproject a).trans ((he a).trans (map_zero (project a)).symm)

variable [factorCoords : ∀ a : ι, HasProduct (fun _ : Fin n ↦ (R a).X)]
  [factorWords : ∀ a : ι, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R a).X)]
  [factorEq : ∀ a : ι, HasTupleEqualizer[(R a).X,k,n]]

local notation "Loci[" F "," k "," n "]" =>
  (fun a ↦ higherInfinitesimalsTuple (CommRingObjCat.X (F a)) k n)

variable [HasProduct Loci[R,k,n]]

private def indexedCoordinate (i : Fin n) : (∏ᶜ Loci[R,k,n]) ⟶ P.X :=
  Fan.IsLimit.lift h (fun a ↦ Pi.π Loci[R,k,n] a ≫ coord (R a).X k n i)

private theorem indexedCoordinate_proj (i : Fin n) (a : ι) :
    indexedCoordinate k n p h i ≫ (p a).hom = Pi.π Loci[R,k,n] a ≫ coord (R a).X k n i :=
  Fan.IsLimit.fac h _ a

private theorem indexedCoordinate_equations (word : Fin (k + 1) → Fin n) :
    (∏ j, indexedCoordinate k n p h (word j)) = 0 := by
  apply (indexedProductRing_monomial_eq_zero_iff k n p h _ word).2
  intro a
  simp only [indexedCoordinate_proj]
  exact prod_coord (R a).X k n (Pi.π Loci[R,k,n] a) word

variable
  [productCoords : HasProduct (fun _ : Fin n ↦ P.X)]
  [productWords : HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [productEq : HasTupleEqualizer[P.X,k,n]]

/-- The native tuple locus of the supplied product ring is the indexed product of the factor
loci. The inverse lifts the paired carrier coordinates, using the joint word equations. -/
@[no_expose]
def indexedProductRingIso : higherInfinitesimalsTuple P.X k n ≅ ∏ᶜ Loci[R,k,n] where
  hom := Pi.lift (fun a ↦ map k n (p a))
  inv := lift P.X k n (indexedCoordinate k n p h) (indexedCoordinate_equations k n p h)
  hom_inv_id := by
    apply hom_ext P.X k n
    intro i
    apply Fan.IsLimit.hom_ext h
    intro a
    change ((_ ≫ _) ≫ coord P.X k n i) ≫ (p a).hom = _
    simp only [Category.assoc, lift_coord_assoc, indexedCoordinate_proj,
      Pi.lift_comp_π_assoc, map_coord, Category.id_comp, fan_mk_proj]
  inv_hom_id := by
    apply Pi.hom_ext
    intro a
    apply hom_ext (R a).X k n
    intro i
    simp only [Category.assoc, Pi.lift_comp_π, map_coord, lift_coord_assoc, indexedCoordinate_proj,
      Category.id_comp]

/-- Each projection of the comparison is the induced map of the original ring projection. -/
@[reassoc (attr := simp)]
theorem indexedProductRingIso_hom_π (a : ι) :
    (indexedProductRingIso k n p h).hom ≫ Pi.π Loci[R,k,n] a = map k n (p a) :=
  Pi.lift_comp_π _ _

/-- The inverse comparison pairs the original factor coordinates through the carrier fan. -/
@[reassoc (attr := simp)]
theorem indexedProductRingIso_inv_coord_proj (i : Fin n) (a : ι) :
    (indexedProductRingIso k n p h).inv ≫ coord P.X k n i ≫ (p a).hom =
      Pi.π Loci[R,k,n] a ≫ coord (R a).X k n i := by
  unfold indexedProductRingIso
  rw [lift_coord_assoc, indexedCoordinate_proj]

end CategoryTheory.higherInfinitesimalsTuple
