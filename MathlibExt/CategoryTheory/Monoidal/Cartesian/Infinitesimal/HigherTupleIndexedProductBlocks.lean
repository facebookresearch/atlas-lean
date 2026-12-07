/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRing

/-!
# Flattening dependent blocks of product rings and their higher tuples

The carrier comparison respects the original composite ring projections. On higher
infinitesimal loci it agrees with the native `piPiIso` after the blockwise comparisons.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj MonObj RingObj CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w x

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

private def ringFanLift {I : Type*} {P Q : CommRingObjCat C} {A : I → CommRingObjCat C}
    (q : ∀ i, Q ⟶ A i) (h : IsLimit (Fan.mk Q.X (fun i ↦ (q i).hom)))
    (p : ∀ i, P ⟶ A i) : P ⟶ Q where
  hom := Fan.IsLimit.lift h (fun i ↦ (p i).hom)
  isRingHom := by
    let m : P.X ⟶ Q.X := Fan.IsLimit.lift h (fun i ↦ (p i).hom)
    have hm (i : I) : m ≫ (q i).hom = (p i).hom := Fan.IsLimit.fac h _ i
    refine { zero_hom := ?_, one_hom := ?_, add_hom := ?_, mul_hom := ?_ }
    · apply Fan.IsLimit.hom_ext h
      intro i
      change (ζ ≫ m) ≫ (q i).hom = ζ ≫ (q i).hom
      rw [Category.assoc, hm, IsAddMonHom.zero_hom, IsAddMonHom.zero_hom]
    · apply Fan.IsLimit.hom_ext h
      intro i
      change (σ ≫ m) ≫ (q i).hom = ((m ⊗ₘ m) ≫ σ) ≫ (q i).hom
      rw [Category.assoc, hm, Category.assoc, IsAddMonHom.add_hom,
        IsAddMonHom.add_hom (q i).hom, ← Category.assoc, ← hm i, tensorHom_comp_tensorHom]
    · apply Fan.IsLimit.hom_ext h
      intro i
      change (η ≫ m) ≫ (q i).hom = η ≫ (q i).hom
      rw [Category.assoc, hm, IsMonHom.one_hom, IsMonHom.one_hom]
    · apply Fan.IsLimit.hom_ext h
      intro i
      change (μ ≫ m) ≫ (q i).hom = ((m ⊗ₘ m) ≫ μ) ≫ (q i).hom
      rw [Category.assoc, hm, Category.assoc, IsMonHom.mul_hom,
        IsMonHom.mul_hom (q i).hom, ← Category.assoc, ← hm i, tensorHom_comp_tensorHom]

private theorem ringFanLift_comp {I : Type*} {P Q : CommRingObjCat C} {A : I → CommRingObjCat C}
    (q : ∀ i, Q ⟶ A i) (h : IsLimit (Fan.mk Q.X (fun i ↦ (q i).hom)))
    (p : ∀ i, P ⟶ A i) (i : I) : ringFanLift q h p ≫ q i = p i :=
  CommRingObjCat.hom_ext (Fan.IsLimit.fac h _ i)

variable {I : Type w} {J : I → Type x} {P Q : CommRingObjCat C}
  {U : I → CommRingObjCat C} {R : ∀ i, J i → CommRingObjCat C}
  (q : ∀ i, P ⟶ U i) (p : ∀ i j, U i ⟶ R i j) (r : ∀ s : Σ i, J i, Q ⟶ R s.1 s.2)
  (hq : IsLimit (Fan.mk P.X (fun i ↦ (q i).hom)))
  (hp : ∀ i, IsLimit (Fan.mk (U i).X (fun j ↦ (p i j).hom)))
  (hr : IsLimit (Fan.mk Q.X (fun s ↦ (r s).hom)))

/-- The actual iterated and flattened carrier products are isomorphic as ring objects. -/
def indexedRingBlockIso (hq : IsLimit (Fan.mk P.X (fun i ↦ (q i).hom)))
    (hp : ∀ i, IsLimit (Fan.mk (U i).X (fun j ↦ (p i j).hom)))
    (hr : IsLimit (Fan.mk Q.X (fun s ↦ (r s).hom))) : P ≅ Q := by
  let a : P ⟶ Q := ringFanLift r hr (fun s ↦ q s.1 ≫ p s.1 s.2)
  let b (i : I) : Q ⟶ U i := ringFanLift (p i) (hp i) (fun j ↦ r ⟨i, j⟩)
  let c : Q ⟶ P := ringFanLift q hq b
  have ha (s : Σ i, J i) : a ≫ r s = q s.1 ≫ p s.1 s.2 := ringFanLift_comp ..
  have hb (i : I) (j : J i) : b i ≫ p i j = r ⟨i, j⟩ := ringFanLift_comp ..
  have hc (i : I) : c ≫ q i = b i := ringFanLift_comp ..
  have hcomp (i : I) (j : J i) : ((a ≫ c) ≫ q i) ≫ p i j = q i ≫ p i j := by
    rw [Category.assoc a c, Category.assoc a, hc, hb, ha]
  refine ({ hom := a, inv := c, hom_inv_id := ?_, inv_hom_id := ?_ } : P ≅ Q)
  · apply CommRingObjCat.hom_ext
    apply Fan.IsLimit.hom_ext hq
    intro i
    apply Fan.IsLimit.hom_ext (hp i)
    intro j
    change (((a ≫ c) ≫ q i) ≫ p i j).hom = ((𝟙 P ≫ q i) ≫ p i j).hom
    rw [Category.id_comp]
    exact congrArg CommRingObjCat.Hom.hom (hcomp i j)
  · apply CommRingObjCat.hom_ext
    apply Fan.IsLimit.hom_ext hr
    intro s
    change ((c ≫ a) ≫ r s).hom = (𝟙 Q ≫ r s).hom
    rw [Category.assoc, ha, ← Category.assoc c, hc, hb, Category.id_comp]

/-- The flattened leg is the literal composite of its two original projections. -/
theorem indexedRingBlockIso_hom_π (s : Σ i, J i) :
    (indexedRingBlockIso q p r hq hp hr).hom ≫ r s = q s.1 ≫ p s.1 s.2 :=
  ringFanLift_comp ..

local notation "HasTupleEq[" A "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap A (Int.castRingHom (𝟙_ _ ⟶ A)) (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ A) ≫ PolynomialLocus.zeroPoint A (Fin (k + 1) → Fin n))
local notation "L[" A "]" => higherInfinitesimalsTuple (CommRingObjCat.X A)

variable (k n : ℕ)
  [∀ i j, HasProduct (fun _ : Fin n ↦ (R i j).X)]
  [∀ i j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i j).X)]
  [∀ i j, HasTupleEq[(R i j).X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (U i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (U i).X)]
  [∀ i, HasTupleEq[(U i).X,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEq[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)] [HasTupleEq[Q.X,k,n]]
  [∀ i, HasProduct (fun j ↦ L[R i j] k n)] [HasProduct (fun i ↦ L[U i] k n)]
  [HasProduct (fun i ↦ ∏ᶜ fun j ↦ L[R i j] k n)]
  [HasProduct (fun s : Σ i, J i ↦ L[R s.1 s.2] k n)]

/-- The two ways to flatten the native tuple comparisons agree on the actual Sigma product.
The dependent product flattening on factor loci is Mathlib's `piPiIso`. -/
theorem indexedRingBlockIso_tupleComparison :
    map k n (indexedRingBlockIso q p r hq hp hr).hom ≫ (indexedProductRingIso k n r hr).hom =
      (indexedProductRingIso k n q hq).hom ≫
        Limits.Pi.map (fun i ↦ (indexedProductRingIso k n (p i) (hp i)).hom) ≫
        (piPiIso J (fun i j ↦ L[R i j] k n)).hom := by
  apply Pi.hom_ext
  intro s
  have hh : (piPiIso J (fun i j ↦ L[R i j] k n)).hom ≫ Pi.π _ s =
      Pi.π _ s.1 ≫ Pi.π (fun j ↦ L[R s.1 j] k n) s.2 := Pi.lift_comp_π _ s
  simp only [Category.assoc, hh, Pi.map_π_assoc, indexedProductRingIso_hom_π,
    indexedProductRingIso_hom_π_assoc]
  rw [← map_comp, ← map_comp, indexedRingBlockIso_hom_π]

end CategoryTheory.higherInfinitesimalsTuple
