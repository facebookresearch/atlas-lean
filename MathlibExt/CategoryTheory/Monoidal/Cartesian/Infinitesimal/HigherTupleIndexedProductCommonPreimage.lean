/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFactorMaps
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Common preimages for selected factor maps of higher tuples

Each used source factor must supply a single higher tuple for all target factors selecting it.
The remaining source factors can be filled with the native lift of the all-zero coordinates.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {I J : Type u} {P Q : CommRingObjCat (Type u)}
  {R : I → CommRingObjCat (Type u)} {S : J → CommRingObjCat (Type u)}
  (choose : J → I) (r : ∀ j, R (choose j) ⟶ S j) (k n : ℕ)
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)]
  [∀ j, HasTupleEqualizer[(S j).X,k,n]]

local notation "A" => (fun i ↦ higherInfinitesimalsTuple (CommRingObjCat.X (R i)) k n)
local notation "B" => (fun j ↦ higherInfinitesimalsTuple (CommRingObjCat.X (S j)) k n)

/-- A point of the target product is in the literal image precisely when each used source
label has a common native tuple preimage for all the target factors selecting it. -/
theorem mem_range_selectedFactorTupleMap_iff (y : ∏ᶜ B) :
    y ∈ Set.range (Pi.map' (f := A) (g := B) choose (fun j ↦ map k n (r j))) ↔
      ∀ i, (∃ j, choose j = i) → ∃ x : A i,
        ∀ j (h : choose j = i), map k n (r j) (h.symm ▸ x) = Pi.π B j y := by
  have project (z : ∏ᶜ A) (j : J) :
      Pi.π B j (Pi.map' (f := A) (g := B) choose (fun j ↦ map k n (r j)) z) =
        map k n (r j) (Pi.π A (choose j) z) :=
    ConcreteCategory.congr_hom (Pi.map'_comp_π (f := A) (g := B) choose (fun j ↦ map k n (r j)) j) z
  constructor
  · rintro ⟨z, rfl⟩ i _
    refine ⟨Pi.π A i z, fun j h ↦ ?_⟩
    subst i
    exact (project z j).symm
  · intro hy
    classical
    let z (i : I) : A i := if h : ∃ j, choose j = i then Classical.choose (hy i h) else
      lift (R i).X k n (fun _ ↦ (0 : PUnit.{u + 1} ⟶ (R i).X))
        (fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) rfl) PUnit.unit
    let zProd : ∏ᶜ A := Pi.lift (fun i ↦ ↾fun _ : PUnit.{u + 1} ↦ z i) PUnit.unit
    refine ⟨zProd, ?_⟩
    let left : PUnit.{u + 1} ⟶ ∏ᶜ B :=
      ↾fun _ ↦ Pi.map' (f := A) (g := B) choose (fun j ↦ map k n (r j)) zProd
    let right : PUnit.{u + 1} ⟶ ∏ᶜ B := ↾fun _ ↦ y
    have eq : left = right := by
      apply Pi.hom_ext
      intro j
      apply ConcreteCategory.hom_ext
      intro t
      change Pi.π B j (Pi.map' (f := A) (g := B) choose (fun j ↦ map k n (r j)) zProd) = Pi.π B j y
      rw [project]
      have hj : Pi.π A (choose j) zProd = z (choose j) := Types.pi_lift_π_apply' _ _ _ _
      rw [hj]
      have hit : ∃ j', choose j' = choose j := ⟨j, rfl⟩
      dsimp only [z]
      rw [dite_eq_left hit]
      exact Classical.choose_spec (hy (choose j) hit) j rfl
    exact ConcreteCategory.congr_hom eq PUnit.unit

variable (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
  (hq : IsLimit (Fan.mk Q.X (fun j ↦ (q j).hom)))
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTupleEqualizer[Q.X,k,n]]

/-- The same criterion applies to the actual tuple map of the supplied carrier fan lift,
reading each target coordinate through the native indexed tuple comparison. -/
theorem mem_range_selectedCarrierTupleMap_iff
    (hp : IsLimit (Fan.mk P.X (fun i ↦ (p i).hom))) (y : higherInfinitesimalsTuple Q.X k n) :
    y ∈ Set.range (map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq)) ↔
      ∀ i, (∃ j, choose j = i) → ∃ x : A i,
        ∀ j (h : choose j = i), map k n (r j) (h.symm ▸ x) =
          Pi.π B j ((indexedProductRingIso k n q hq).hom y) := by
  rw [← mem_range_selectedFactorTupleMap_iff choose r k n]
  let e := indexedProductRingIso k n p hp
  let d := indexedProductRingIso k n q hq
  have commute (x : higherInfinitesimalsTuple P.X k n) :
      d.hom (map k n (indexedRingFactorMap id (fun j ↦ p (choose j) ≫ r j) q hq) x) =
        Pi.map' (f := A) (g := B) choose (fun j ↦ map k n (r j)) (e.hom x) :=
    ConcreteCategory.congr_hom (indexedProductRingIso_selectedFactorMap choose p q hq r k n hp) x
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e.hom x, (commute x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨e.inv x, d.toEquiv.injective ((commute (e.inv x)).trans ?_)⟩
    rw [Iso.inv_hom_id_apply]
    exact hx

end CategoryTheory.higherInfinitesimalsTuple
