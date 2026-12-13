/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularProduct
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Integer-indexed triangular products with a genuine lower support bound

The full integer product of a family zero below r0 is the Nat product of its
original positive rows r0+n. The limiting fan and indexNatIso are earned from
native product universality and the actual zero objects, not supplied as data.
The original166 triangular Iso then gives its integer-indexed counterpart and
coordinate formulas, with no new inverse recursion or finite-prefix work.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]

/-- The actual positive-row number at an integer above its lower bound. -/
def positiveIndex (r₀ i : ℤ) : ℕ := (i - r₀).toNat

theorem positiveIndex_eq (r₀ i : ℤ) (hi : r₀ ≤ i) :
    r₀ + (positiveIndex r₀ i : ℤ) = i := by
  dsimp [positiveIndex]
  rw [Int.toNat_of_nonneg (by omega)]
  omega

/-- The actual family of positive integer rows, without a new datatype. -/
abbrev positiveFamily (r₀ : ℤ) (X : ℤ → C) : ℕ → C := fun n => X (r₀ + (n : ℤ))

/-- Extend any positive cone to the full integer family by its unique zero lower rows. -/
def extendPositiveRow (r₀ : ℤ) (X : ℤ → C) (A : C)
    (f : ∀ n, A ⟶ positiveFamily r₀ X n) (i : ℤ) : A ⟶ X i :=
  if hi : r₀ ≤ i then
    f (positiveIndex r₀ i) ≫ eqToHom (congrArg X (positiveIndex_eq r₀ i hi))
  else 0

theorem extendPositiveRow_positive (r₀ : ℤ) (X : ℤ → C) (A : C)
    (f : ∀ n, A ⟶ positiveFamily r₀ X n) (n : ℕ) :
    extendPositiveRow r₀ X A f (r₀ + (n : ℤ)) = f n := by
  have hi : r₀ ≤ r₀ + (n : ℤ) := by omega
  have hn : positiveIndex r₀ (r₀ + (n : ℤ)) = n := by dsimp [positiveIndex]; omega
  simp [extendPositiveRow, hi, hn]

/-- The positive projections of the GIVEN full integer product form the original cone. -/
def positiveProductFan (r₀ : ℤ) (X : ℤ → C) [HasProduct X] :
    Fan (positiveFamily r₀ X) := Fan.mk (∏ᶜ X) (fun n => Pi.π X (r₀ + (n : ℤ)))

/-- Actual lower-row zero objects earn the positive product universal property. -/
def positiveProductFanIsLimit (r₀ : ℤ) (X : ℤ → C) [HasProduct X]
    (hx : ∀ i : ℤ, i < r₀ → IsZero (X i)) : IsLimit (positiveProductFan r₀ X) :=
  Fan.IsLimit.mk _
    (fun s => Pi.lift (extendPositiveRow r₀ X s.pt s.proj))
    (fun s n => by
      rw [Pi.lift_comp_π]
      exact extendPositiveRow_positive r₀ X s.pt s.proj n)
    (fun s m hm => by
      apply Pi.hom_ext
      intro i
      rw [Pi.lift_comp_π]
      by_cases hi : r₀ ≤ i
      · rw [extendPositiveRow, dif_pos hi,
          ← Pi.π_comp_eqToHom X (positiveIndex_eq r₀ i hi), ← Category.assoc,
          hm (positiveIndex r₀ i)]
      · exact (hx i (by omega)).eq_of_tgt _ _)

section IndexIso

variable (r₀ : ℤ) (X : ℤ → C) [HasProduct X]
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))

local instance : HasProduct (positiveFamily r₀ X) :=
  HasLimit.mk ⟨positiveProductFan r₀ X, positiveProductFanIsLimit r₀ X hx⟩

/-- The full integer product has the EARNED Nat indexing Iso from its original positive cone. -/
def indexNatIso : ∏ᶜ X ≅ ∏ᶜ positiveFamily r₀ X :=
  IsLimit.conePointUniqueUpToIso (positiveProductFanIsLimit r₀ X hx)
    (productIsProduct (positiveFamily r₀ X))

@[reassoc (attr := simp)]
theorem indexNatIso_hom_π (n : ℕ) :
    (indexNatIso r₀ X hx).hom ≫ Pi.π (positiveFamily r₀ X) n =
      Pi.π X (r₀ + (n : ℤ)) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk n)

@[reassoc (attr := simp)]
theorem indexNatIso_inv_π (n : ℕ) :
    (indexNatIso r₀ X hx).inv ≫ Pi.π X (r₀ + (n : ℤ)) =
      Pi.π (positiveFamily r₀ X) n :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ (Discrete.mk n)

end IndexIso

section IndexFamilies

variable (r₀ : ℤ) (X X' : ℤ → C) [HasProduct X] [HasProduct X']
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))
  (hx' : ∀ i : ℤ, i < r₀ → IsZero (X' i)) (x : ∀ i, X i ⟶ X' i)

local instance : HasProduct (positiveFamily r₀ X) :=
  HasLimit.mk ⟨positiveProductFan r₀ X, positiveProductFanIsLimit r₀ X hx⟩
local instance : HasProduct (positiveFamily r₀ X') :=
  HasLimit.mk ⟨positiveProductFan r₀ X', positiveProductFanIsLimit r₀ X' hx'⟩

/-- The computed indexing Iso is natural under actual full-integer family morphisms. -/
@[reassoc]
theorem indexNatIso_naturality :
    Pi.map x ≫ (indexNatIso r₀ X' hx').hom =
      (indexNatIso r₀ X hx).hom ≫ Pi.map (fun n : ℕ => x (r₀ + (n : ℤ))) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, indexNatIso_hom_π, Pi.map_π,
    indexNatIso_hom_π_assoc, Pi.map_π_assoc]

end IndexFamilies

section IntegerTriangular

variable (r₀ : ℤ) (X Y : ℤ → C) [HasProduct X] [HasProduct Y]
  (hx : ∀ i : ℤ, i < r₀ → IsZero (X i))
  (hy : ∀ i : ℤ, i < r₀ → IsZero (Y i))
  (d : ∀ n, X (r₀ + (n : ℤ)) ≅ Y (r₀ + (n : ℤ)))
  (a : ∀ n, (k : Fin n) → X (r₀ + (k.val : ℤ)) ⟶ Y (r₀ + (n : ℤ)))

local instance : HasProduct (positiveFamily r₀ X) :=
  HasLimit.mk ⟨positiveProductFan r₀ X, positiveProductFanIsLimit r₀ X hx⟩
local instance : HasProduct (positiveFamily r₀ Y) :=
  HasLimit.mk ⟨positiveProductFan r₀ Y, positiveProductFanIsLimit r₀ Y hy⟩

/-- Reindex the SAME original Nat triangular Iso to the two full integer products. -/
def integerLowerTriangularIso : ∏ᶜ X ≅ ∏ᶜ Y :=
  indexNatIso r₀ X hx ≪≫
    lowerTriangularIso (positiveFamily r₀ X) (positiveFamily r₀ Y) d a ≪≫
      (indexNatIso r₀ Y hy).symm

/-- The original finite earlier-row formula holds at each actual integer r0+n. -/
@[reassoc]
theorem integerLowerTriangularIso_hom_π (n : ℕ) :
    (integerLowerTriangularIso r₀ X Y hx hy d a).hom ≫ Pi.π Y (r₀ + (n : ℤ)) =
      Pi.π X (r₀ + (n : ℤ)) ≫ (d n).hom +
        ∑ k : Fin n, Pi.π X (r₀ + (k.val : ℤ)) ≫ a n k := by
  simp only [integerLowerTriangularIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    indexNatIso_inv_π, lowerTriangularIso_hom_π, Preadditive.comp_add,
    Preadditive.comp_sum, indexNatIso_hom_π_assoc]

/-- The actual inverse retains the existing166 recursively earned rows, without a new recursion. -/
@[reassoc]
theorem integerLowerTriangularIso_inv_π (n : ℕ) :
    (integerLowerTriangularIso r₀ X Y hx hy d a).inv ≫ Pi.π X (r₀ + (n : ℤ)) =
      (indexNatIso r₀ Y hy).hom ≫
        lowerTriangularInverseRow (positiveFamily r₀ X) (positiveFamily r₀ Y) d a n := by
  simp only [integerLowerTriangularIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    indexNatIso_inv_π, lowerTriangularIso_inv_π]

/-- Lower target rows are the original unique zero morphisms. -/
theorem integerLowerTriangularIso_hom_π_below (i : ℤ) (hi : i < r₀) :
    (integerLowerTriangularIso r₀ X Y hx hy d a).hom ≫ Pi.π Y i = 0 :=
  (hy i hi).eq_zero_of_tgt _

/-- Lower inverse rows are likewise the original unique zero morphisms. -/
theorem integerLowerTriangularIso_inv_π_below (i : ℤ) (hi : i < r₀) :
    (integerLowerTriangularIso r₀ X Y hx hy d a).inv ≫ Pi.π X i = 0 :=
  (hx i hi).eq_zero_of_tgt _

/-- The first actual inverse integer row is the original first projection and diagonal inverse. -/
theorem integerLowerTriangularIso_inv_first :
    (integerLowerTriangularIso r₀ X Y hx hy d a).inv ≫ Pi.π X r₀ =
      Pi.π Y r₀ ≫ (show Y r₀ ⟶ X r₀ from by simpa only [add_zero] using (d 0).inv) := by
  simpa only [Nat.cast_zero, add_zero, lowerTriangularInverseRow_zero, Category.assoc,
    indexNatIso_hom_π_assoc] using integerLowerTriangularIso_inv_π r₀ X Y hx hy d a 0

end IntegerTriangular

end CategoryTheory.Limits.Pi
