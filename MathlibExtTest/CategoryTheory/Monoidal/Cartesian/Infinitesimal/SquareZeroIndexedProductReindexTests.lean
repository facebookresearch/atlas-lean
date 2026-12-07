/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductReindex
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.RingTheory.DualNumber

/-! Repeated labels retain distinct source coordinates and nonzero mixed products. -/

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj CommRingObj RingObj DualNumber

noncomputable section

namespace SquareZeroIndexedProductReindexTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev E := DualNumber (DualNumber ℤ)
private abbrev D (R : Type) [CommRing R] := firstOrderInfinitesimals R
private abbrev I := Fin 3
private abbrev J := Fin 3
private abbrev P := I → E
private abbrev Q := J → E
private def u (j : J) : I := if j = 1 then 0 else 1

private abbrev projection {K : Type} (i : K) : (K → E) ⟶ E := ↾fun x ↦ x i
private instance {K : Type} (i : K) : IsRingHom (projection i) where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private def carrierLimit (K : Type) : IsLimit (Fan.mk (K → E) projection) :=
  Fan.IsLimit.mk _ (fun s ↦ ↾fun x i ↦ s.proj i x) (fun _ _ ↦ rfl) (fun s m hm ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (hm i) x)

private abbrev isoP := indexedProductDiskIso (R := fun _ : I ↦ E) projection (carrierLimit I)
private abbrev isoQ := indexedProductDiskIso (R := fun _ : J ↦ E) projection (carrierLimit J)
private abbrev reindex := indexedDiskReindex (R := fun _ : I ↦ E) u projection projection
  (carrierLimit J)
private abbrev pickI (i : I) := Pi.π (fun _ : I ↦ D E) i
private abbrev pickJ (j : J) := Pi.π (fun _ : J ↦ D E) j
private abbrev select : (∏ᶜ fun _ : I ↦ D E) ⟶ (∏ᶜ fun _ : J ↦ D E) :=
  Pi.map' u (fun _ ↦ 𝟙 (D E))

private def outer (n : ℤ) : E := TrivSqZeroExt.inr (n : DualNumber ℤ)
private def inner (n : ℤ) : E :=
  TrivSqZeroExt.inl (TrivSqZeroExt.inr n : DualNumber ℤ)

private theorem inner_sq (n : ℤ) : inner n * inner n = 0 := by
  let a : DualNumber ℤ := TrivSqZeroExt.inr n
  calc
    inner n * inner n = (TrivSqZeroExt.inl (a * a) : E) :=
      TrivSqZeroExt.inl_mul_inl (DualNumber ℤ) a a
    _ = 0 := by
      have h : a * a = 0 := TrivSqZeroExt.inr_mul_inr ℤ n n
      rw [h, TrivSqZeroExt.inl_zero]

private def raw (b : Bool) (i : I) : E :=
  if b then outer (if i = 0 then 1 else if i = 1 then 2 else 5)
  else inner (if i = 0 then 4 else if i = 1 then 3 else 7)

private def pt : Bool ⟶ D P := firstOrderInfinitesimals.lift (↾raw)
  (ConcreteCategory.hom_ext _ _ (fun b ↦ funext fun i ↦ by
    cases b
    · exact inner_sq _
    · exact TrivSqZeroExt.inr_mul_inr _ _ _))

private theorem coord (b : Bool) : ι P (pt b) = raw b := by
  have h : pt ≫ ι P = ↾raw := by
    unfold pt
    rw [lift_ι]
  exact ConcreteCategory.congr_hom h b

private theorem isoP_coord (z : D P) (i : I) : ι E (pickI i (isoP.hom z)) = (ι P z) i := by
  have h := indexedProductDiskIso_hom_π (R := fun _ : I ↦ E) projection (carrierLimit I) i
  have t := ConcreteCategory.congr_hom
    ((congrArg (fun f ↦ f ≫ ι E) h).trans (map_ι (projection i))) z
  exact t

private theorem isoQ_coord (z : D Q) (j : J) : ι E (pickJ j (isoQ.hom z)) = (ι Q z) j := by
  have h := indexedProductDiskIso_hom_π (R := fun _ : J ↦ E) projection (carrierLimit J) j
  have t := ConcreteCategory.congr_hom
    ((congrArg (fun f ↦ f ≫ ι E) h).trans (map_ι (projection j))) z
  exact t

-- Read the native factor map via its projection, not via disk reindexing naturality.
private theorem selected (z : D P) (j : J) :
    ι E (pickJ j (select (isoP.hom z))) = (ι P z) (u j) := by
  have h : select ≫ pickJ j = pickI (u j) := by
    rw [select, Pi.map'_comp_π, Category.comp_id]
  exact (congrArg (fun f ↦ ι E (f (isoP.hom z))) h).trans (isoP_coord z (u j))

-- Independently reduce the disk map to its native carrier fan lift.
private theorem carrier (z : D P) (j : J) : (ι Q (reindex z)) j = (ι P z) (u j) := by
  let r : P ⟶ Q := Fan.IsLimit.lift (carrierLimit J) (fun j ↦ projection (u j))
  let := isRingHom_selectedFanLift (R := fun _ : I ↦ E) u projection projection (carrierLimit J)
  have h : reindex ≫ ι Q = ι P ≫ r := map_ι r
  have h' : r ≫ projection j = projection (u j) := Fan.IsLimit.fac (carrierLimit J) _ j
  exact (congrArg (fun f : D P ⟶ Q ↦ f z j) h).trans
    (ConcreteCategory.congr_hom h' (ι P z))

private def selectedAt (z : D P) (j : J) : E := ι E (pickJ j (select (isoP.hom z)))
private def reindexedAt (z : D P) (j : J) : E := ι E (pickJ j (isoQ.hom (reindex z)))

example : (selectedAt (pt true) 0).snd.fst = 2 ∧ (selectedAt (pt true) 1).snd.fst = 1 ∧
    (selectedAt (pt true) 2).snd.fst = 2 := by
  simp only [selectedAt, selected, coord]
  exact ⟨rfl, rfl, rfl⟩

example : (reindexedAt (pt true) 0).snd.fst = 2 ∧ (reindexedAt (pt true) 1).snd.fst = 1 ∧
    (reindexedAt (pt true) 2).snd.fst = 2 := by
  simp only [reindexedAt, isoQ_coord, carrier, coord]
  exact ⟨rfl, rfl, rfl⟩

-- Multiply in the native source disk before selecting.
private theorem source_product_coord (j : J) :
    selectedAt (multiply P (pt true, pt false)) j = raw true (u j) * raw false (u j) := by
  rw [selectedAt, selected]
  have h := ConcreteCategory.congr_hom (multiply_ι P) ((pt true, pt false) : D P ⊗ D P)
  change ι P (multiply P (pt true, pt false)) = ι P (pt true) * ι P (pt false) at h
  rw [h, coord, coord]
  rfl

-- Independently apply both disk maps and multiply in the native target disk.
private theorem target_product_coord (j : J) :
    ι E (pickJ j (isoQ.hom (multiply Q (reindex (pt true), reindex (pt false))))) =
      raw true (u j) * raw false (u j) := by
  rw [isoQ_coord]
  have h := ConcreteCategory.congr_hom (multiply_ι Q)
    ((reindex (pt true), reindex (pt false)) : D Q ⊗ D Q)
  change ι Q (multiply Q (reindex (pt true), reindex (pt false))) =
    ι Q (reindex (pt true)) * ι Q (reindex (pt false)) at h
  rw [h]
  change (ι Q (reindex (pt true))) j * (ι Q (reindex (pt false))) j = _
  rw [carrier, carrier, coord, coord]

example : (selectedAt (multiply P (pt true, pt false)) 0).snd.snd = 6 ∧
    (selectedAt (multiply P (pt true, pt false)) 1).snd.snd = 4 ∧
    (selectedAt (multiply P (pt true, pt false)) 2).snd.snd = 6 := by
  simp only [source_product_coord]
  exact ⟨rfl, rfl, rfl⟩

private def targetAt (j : J) : E :=
  ι E (pickJ j (isoQ.hom (multiply Q (reindex (pt true), reindex (pt false)))))

example : (targetAt 0).snd.snd = 6 ∧ (targetAt 1).snd.snd = 4 ∧ (targetAt 2).snd.snd = 6 := by
  simp only [targetAt, target_product_coord]
  exact ⟨rfl, rfl, rfl⟩

private abbrev K := PEmpty.{1}
private abbrev EmptyCarrier := K → E
private def emptySelector (k : K) : I := PEmpty.elim k
private abbrev emptyCarrierMap : P ⟶ EmptyCarrier :=
  Fan.IsLimit.lift (carrierLimit K) (fun k ↦ projection (emptySelector k))
private abbrev emptyReindex := indexedDiskReindex (R := fun _ : I ↦ E)
  emptySelector projection projection (carrierLimit K)

private theorem emptyCarrier_zero (x : P) : emptyCarrierMap x = (0 : EmptyCarrier) := by
  change (fun k : K ↦ x (emptySelector k)) = 0
  funext k
  exact PEmpty.elim k

-- Compute the native disk map of the empty carrier lift on both inputs.
example : pt ≫ emptyReindex = CartesianMonoidalCategory.toUnit Bool ≫ zero EmptyCarrier := by
  apply firstOrderInfinitesimals.hom_ext
  let := isRingHom_selectedFanLift (R := fun _ : I ↦ E) emptySelector projection projection
    (carrierLimit K)
  have h : emptyReindex ≫ ι EmptyCarrier = ι P ≫ emptyCarrierMap :=
    map_ι (show P ⟶ EmptyCarrier from emptyCarrierMap)
  rw [Category.assoc, h, toUnit_zero_ι]
  apply ConcreteCategory.hom_ext
  intro b
  exact emptyCarrier_zero (ι P (pt b))

private abbrev xy : D P := multiply P (pt true, pt false)

-- The actual source product has a nonzero mixed term before the empty selection.
example : ((ι P xy) (1 : I)).snd.snd = 6 := by
  have h := ConcreteCategory.congr_hom (multiply_ι P) ((pt true, pt false) : D P ⊗ D P)
  change ι P xy = ι P (pt true) * ι P (pt false) at h
  rw [h, coord, coord]
  rfl

private def emptyTuple : (𝟙_ Type) ⟶ ∏ᶜ fun _ : K ↦ D E :=
  Pi.lift (fun k ↦ PEmpty.elim k)

-- The native target product has no projections to fill after selecting from the product.
example : (↾fun _ : 𝟙_ Type ↦ xy) ≫ isoP.hom ≫ Pi.map' emptySelector (fun _ ↦ 𝟙 (D E)) =
    emptyTuple := by
  apply Pi.hom_ext
  intro k
  exact PEmpty.elim k

end SquareZeroIndexedProductReindexTest
