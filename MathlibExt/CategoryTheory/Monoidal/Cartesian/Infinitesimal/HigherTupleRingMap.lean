/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection

/-!
# Change of ring for higher infinitesimal tuples

A morphism of commutative ring objects acts coordinatewise on higher infinitesimal tuples.
The native Yoneda ring map preserves the products and zero defining the loci. The resulting
maps preserve identities and composition and commute with coordinate selection, including
repeated labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (k n : ℕ) {R S : CommRingObjCat C}
  [HasProduct (fun _ : Fin n ↦ R.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)] [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)] [HasTupleEqualizer[S.X,k,n]]

/-- Apply a morphism of commutative ring objects to each coordinate of a higher tuple. -/
def map (f : R ⟶ S) : higherInfinitesimalsTuple R.X k n ⟶ higherInfinitesimalsTuple S.X k n :=
  lift S.X k n (fun i ↦ coord R.X k n i ≫ f.hom) (fun word ↦ by
    let T := higherInfinitesimalsTuple R.X k n
    let φ := ((yonedaCommRing.map f).app (op T)).hom
    change (∏ j, φ (coord R.X k n (word j))) = 0
    have h : (∏ j, coord R.X k n (word j)) = 0 := by
      simpa only [Category.id_comp] using prod_coord R.X k n (𝟙 T) word
    exact (map_prod φ _ _).symm.trans ((congrArg φ h).trans φ.map_zero))

/-- The induced map acts on each coordinate by the original ring morphism. -/
@[reassoc (attr := simp)]
theorem map_coord (f : R ⟶ S) (i : Fin n) :
    map k n f ≫ coord S.X k n i = coord R.X k n i ≫ f.hom :=
  lift_coord S.X k n _ _ i

/-- The identity ring morphism induces the identity on higher tuples. -/
@[simp]
theorem map_id : map k n (𝟙 R) = 𝟙 (higherInfinitesimalsTuple R.X k n) :=
  hom_ext R.X k n fun i ↦ by
    rw [map_coord, Category.id_comp]
    exact Category.comp_id _

/-- The induced maps preserve composition of ring morphisms. -/
@[reassoc]
theorem map_comp {U : CommRingObjCat C}
    [HasProduct (fun _ : Fin n ↦ U.X)]
    [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ U.X)] [HasTupleEqualizer[U.X,k,n]]
    (f : R ⟶ S) (g : S ⟶ U) : map k n (f ≫ g) = map k n f ≫ map k n g :=
  hom_ext U.X k n fun i ↦ by
    rw [map_coord, Category.assoc, map_coord, ← Category.assoc, map_coord, Category.assoc]
    rfl

/-- Applying a ring morphism commutes with selecting, permuting, or repeating labels. -/
@[reassoc]
theorem map_select {m : ℕ}
    [HasProduct (fun _ : Fin m ↦ R.X)]
    [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R.X)] [HasTupleEqualizer[R.X,k,m]]
    [HasProduct (fun _ : Fin m ↦ S.X)]
    [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ S.X)] [HasTupleEqualizer[S.X,k,m]]
    (f : R ⟶ S) (labels : Fin m → Fin n) :
    map k n f ≫ select S.X k labels = select R.X k labels ≫ map k m f :=
  hom_ext S.X k m fun i ↦ by
    simp only [Category.assoc, select_coord, map_coord, select_coord_assoc]

end CategoryTheory.higherInfinitesimalsTuple
