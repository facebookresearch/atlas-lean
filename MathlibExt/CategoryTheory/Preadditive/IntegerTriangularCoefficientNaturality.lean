/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.IntegerTriangularProduct
public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularProductNaturality

/-!
# Original integer-product coefficient naturality

Family maps commuting with the prescribed diagonal and earlier-row maps
intertwine the original full integer triangular isomorphisms. The Nat products
used in the proof are earned from the original integer products and their
zero rows below the lower bound.

Both maps and all original inverse projections are retained. The first row
uses its original diagonal inverse, and the positive inverse rows use the same
recursively earned countable-product inverse.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]

section IndexInverse

variable (r₀ : ℤ) (X X' : ℤ → C) [HasProduct X] [HasProduct X']
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))
  (hx' : ∀ i : ℤ, i < r₀ → IsZero (X' i)) (x : ∀ i, X i ⟶ X' i)

local instance indexInverseSourceHasProduct : HasProduct (positiveFamily r₀ X) :=
  HasLimit.mk ⟨positiveProductFan r₀ X, positiveProductFanIsLimit r₀ X hx⟩
local instance indexInverseTargetHasProduct : HasProduct (positiveFamily r₀ X') :=
  HasLimit.mk ⟨positiveProductFan r₀ X', positiveProductFanIsLimit r₀ X' hx'⟩

/-- The earned inverse Nat-index comparison retains arbitrary original integer family maps. -/
theorem indexNatIso_inv_naturality :
    Pi.map (fun n : ℕ => x (r₀ + (n : ℤ))) ≫ (indexNatIso r₀ X' hx').inv =
      (indexNatIso r₀ X hx).inv ≫ Pi.map x := by
  have hi := indexNatIso_naturality r₀ X X' hx hx' x
  apply (cancel_epi (indexNatIso r₀ X hx).hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun f => f ≫ (indexNatIso r₀ X' hx').inv) hi.symm

end IndexInverse

section IntegerCoefficients

variable (r₀ : ℤ) (X Y X' Y' : ℤ → C) [HasProduct X] [HasProduct Y]
  [HasProduct X'] [HasProduct Y']
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))
  (hy : ∀ i : ℤ, i < r₀ → IsZero (Y i))
  (hx' : ∀ i : ℤ, i < r₀ → IsZero (X' i))
  (hy' : ∀ i : ℤ, i < r₀ → IsZero (Y' i))
  (d : ∀ n, X (r₀ + (n : ℤ)) ≅ Y (r₀ + (n : ℤ)))
  (a : ∀ n, (k : Fin n) → X (r₀ + (k.val : ℤ)) ⟶ Y (r₀ + (n : ℤ)))
  (d' : ∀ n, X' (r₀ + (n : ℤ)) ≅ Y' (r₀ + (n : ℤ)))
  (a' : ∀ n, (k : Fin n) → X' (r₀ + (k.val : ℤ)) ⟶ Y' (r₀ + (n : ℤ)))
  (x : ∀ i, X i ⟶ X' i) (y : ∀ i, Y i ⟶ Y' i)
  (hd : ∀ n, x (r₀ + (n : ℤ)) ≫ (d' n).hom = (d n).hom ≫ y (r₀ + (n : ℤ)))
  (ha : ∀ n (k : Fin n), x (r₀ + (k.val : ℤ)) ≫ a' n k =
    a n k ≫ y (r₀ + (n : ℤ)))

local instance integerCoefficientSourceHasProduct : HasProduct (positiveFamily r₀ X) :=
  HasLimit.mk ⟨positiveProductFan r₀ X, positiveProductFanIsLimit r₀ X hx⟩
local instance integerCoefficientTargetHasProduct : HasProduct (positiveFamily r₀ Y) :=
  HasLimit.mk ⟨positiveProductFan r₀ Y, positiveProductFanIsLimit r₀ Y hy⟩
local instance integerCoefficientSourcePrimeHasProduct : HasProduct (positiveFamily r₀ X') :=
  HasLimit.mk ⟨positiveProductFan r₀ X', positiveProductFanIsLimit r₀ X' hx'⟩
local instance integerCoefficientTargetPrimeHasProduct : HasProduct (positiveFamily r₀ Y') :=
  HasLimit.mk ⟨positiveProductFan r₀ Y', positiveProductFanIsLimit r₀ Y' hy'⟩

local notation "xp" => fun n : ℕ => x (r₀ + (n : ℤ))
local notation "yp" => fun n : ℕ => y (r₀ + (n : ℤ))
local notation "ix" => indexNatIso r₀ X hx
local notation "iy" => indexNatIso r₀ Y hy
local notation "ix'" => indexNatIso r₀ X' hx'
local notation "iy'" => indexNatIso r₀ Y' hy'
local notation "T" => lowerTriangularIso (positiveFamily r₀ X) (positiveFamily r₀ Y) d a
local notation "T'" => lowerTriangularIso (positiveFamily r₀ X') (positiveFamily r₀ Y') d' a'
local notation "IT" => integerLowerTriangularIso r₀ X Y hx hy d a
local notation "IT'" => integerLowerTriangularIso r₀ X' Y' hx' hy' d' a'

include hd ha

/-- Compatible original integer coefficient maps intertwine the original full-product hom maps. -/
theorem integerLowerTriangularIso_hom_naturality :
    Pi.map x ≫ IT'.hom = IT.hom ≫ Pi.map y := by
  have hix := indexNatIso_naturality r₀ X X' hx hx' x
  have ht : Pi.map xp ≫ T'.hom = T.hom ≫ Pi.map yp :=
    lowerTriangularMap_naturality (positiveFamily r₀ X) (positiveFamily r₀ Y)
      (positiveFamily r₀ X') (positiveFamily r₀ Y') d a d' a' xp yp hd ha
  have hiy := indexNatIso_inv_naturality r₀ Y Y' hy hy' y
  simp only [integerLowerTriangularIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  calc
    _ = (ix.hom ≫ Pi.map xp) ≫ T'.hom ≫ iy'.inv := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ T'.hom ≫ iy'.inv) hix
    _ = ix.hom ≫ T.hom ≫ Pi.map yp ≫ iy'.inv := by
      simpa only [Category.assoc] using congrArg (fun f => ix.hom ≫ f ≫ iy'.inv) ht
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun f => ix.hom ≫ T.hom ≫ f) hiy

/-- The same original coefficient data intertwine the actual full integer inverse maps. -/
theorem integerLowerTriangularIso_inv_naturality :
    Pi.map y ≫ IT'.inv = IT.inv ≫ Pi.map x := by
  have hiy := indexNatIso_naturality r₀ Y Y' hy hy' y
  have ht : Pi.map yp ≫ T'.inv = T.inv ≫ Pi.map xp :=
    lowerTriangularInverseMap_naturality (positiveFamily r₀ X) (positiveFamily r₀ Y)
      (positiveFamily r₀ X') (positiveFamily r₀ Y') d a d' a' xp yp hd ha
  have hix := indexNatIso_inv_naturality r₀ X X' hx hx' x
  simp only [integerLowerTriangularIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  calc
    _ = (iy.hom ≫ Pi.map yp) ≫ T'.inv ≫ ix'.inv := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ T'.inv ≫ ix'.inv) hiy
    _ = iy.hom ≫ T.inv ≫ Pi.map xp ≫ ix'.inv := by
      simpa only [Category.assoc] using congrArg (fun f => iy.hom ≫ f ≫ ix'.inv) ht
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun f => iy.hom ≫ T.inv ≫ f) hix

/-- Every original integer inverse projection retains its original coefficient map. -/
@[reassoc]
theorem integerLowerTriangularIso_inv_projection_naturality (i : ℤ) :
    (Pi.map y ≫ IT'.inv) ≫ Pi.π X' i = (IT.inv ≫ Pi.π X i) ≫ x i := by
  have hp := congrArg (fun f => f ≫ Pi.π X' i)
    (integerLowerTriangularIso_inv_naturality r₀ X Y X' Y' hx hy hx' hy' d a d' a' x y hd ha)
  simpa only [Category.assoc, Pi.map_π] using hp

/-- The positive inverse rows keep the same actual Nat-index comparison and recursive row. -/
@[reassoc]
theorem integerLowerTriangularInverseRow_naturality (n : ℕ) :
    Pi.map y ≫ iy'.hom ≫
        lowerTriangularInverseRow (positiveFamily r₀ X') (positiveFamily r₀ Y') d' a' n =
      (iy.hom ≫ lowerTriangularInverseRow (positiveFamily r₀ X) (positiveFamily r₀ Y) d a n) ≫
        x (r₀ + (n : ℤ)) := by
  have hp := integerLowerTriangularIso_inv_projection_naturality
    r₀ X Y X' Y' hx hy hx' hy' d a d' a' x y hd ha (r₀ + (n : ℤ))
  simpa only [Category.assoc, integerLowerTriangularIso_inv_π,
    integerLowerTriangularIso_inv_π_assoc] using hp

/-- The first original inverse row retains the typed original diagonal inverse. -/
@[reassoc]
theorem integerLowerTriangularIso_inv_first_naturality :
    (Pi.map y ≫ IT'.inv) ≫ Pi.π X' r₀ =
      (Pi.π Y r₀ ≫ (show Y r₀ ⟶ X r₀ from by simpa only [add_zero] using (d 0).inv)) ≫
        x r₀ := by
  have hp := integerLowerTriangularIso_inv_projection_naturality
    r₀ X Y X' Y' hx hy hx' hy' d a d' a' x y hd ha r₀
  simpa only [integerLowerTriangularIso_inv_first] using hp

end IntegerCoefficients

end CategoryTheory.Limits.Pi
