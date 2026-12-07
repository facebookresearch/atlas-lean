/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorImage
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
Selecting the same factor twice retains its mixed quadratic and its nonzero base.
Omitting a surjective ring map can still obstruct a lift of the selected tuple.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackFactorImageTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Base := ZMod 8
private abbrev Selected := Base × ZMod 32
private abbrev Omitted := ZMod 16
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev reduction : Omitted →+* Base := ZMod.castHom (by decide : 8 ∣ 16) Base
private abbrev first : Selected →+* Base := RingHom.fst Base (ZMod 32)

private def internalMap {A B : Type} [CommRing A] [CommRing B] (r : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ r x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun xy ↦ r.map_add xy.1 xy.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun xy ↦ r.map_mul xy.1 xy.2) }

private def rings : Bool → CommRingObjCat (Type)
  | false => CommRingObjCat.mk Selected
  | true => CommRingObjCat.mk Omitted

private def arrows : ∀ i, rings i ⟶ CommRingObjCat.mk Base
  | false => internalMap first
  | true => internalMap reduction

private abbrev tuples (i : Bool) := higherInfinitesimalsTuple (rings i).X 2 2
private abbrev tupleArrows (i : Bool) := map 2 2 (arrows i)
private abbrev srcDiagram := WidePullbackShape.wideCospan (D Base) tuples tupleArrows
private abbrev src : WidePullbackCone tupleArrows := limit.cone srcDiagram
private abbrev srcLim : IsLimit src := limit.isLimit srcDiagram

private abbrev selector {J : Type} (_ : J) : Bool := false
private abbrev tgtDiagram (J : Type) := WidePullbackShape.wideCospan (D Base)
  (fun j : J ↦ tuples (selector j)) (fun j ↦ tupleArrows (selector j))
private abbrev tgt (J : Type) : WidePullbackCone (fun j : J ↦ tupleArrows (selector j)) :=
  limit.cone (tgtDiagram J)
private abbrev tgtLim (J : Type) : IsLimit (tgt J) := limit.isLimit (tgtDiagram J)
private abbrev selection (J : Type) : src.pt ⟶ (tgt J).pt :=
  widePullbackTupleFactorMap arrows selector 2 2 src (tgt J) (tgtLim J)

private def point {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j l, a i * a j * a l = 0) : T ⟶ D S :=
  lift S 2 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ha (word 0) (word 1) (word 2)))

private theorem point_read {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j l, a i * a j * a l = 0) (j : Fin 2) :
    (point a ha ≫ coord S 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ j) PUnit.unit

private theorem compatible {S : Type} [CommRing S] (r : S →+* Base)
    {a : Fin 2 → S} {b : Fin 2 → Base} (ha : ∀ i j l, a i * a j * a l = 0)
    (hb : ∀ i j l, b i * b j * b l = 0) (h : ∀ j, r (a j) = b j) :
    point a ha ≫ map 2 2 (internalMap r) = point b hb := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  intro u
  cases u
  rw [Category.assoc, map_coord, ← Category.assoc]
  change r ((point a ha ≫ coord S 2 2 j) PUnit.unit) = _
  rw [point_read, point_read]
  exact h j

private def baseValues (good : Bool) : Fin 2 → Base := if good then ![4, 4] else ![2, 4]
private def selectedValues (good : Bool) : Fin 2 → Selected :=
  if good then ![(4, 4), (4, 12)] else ![(2, 4), (4, 12)]
private def omitValues : Fin 2 → Omitted := ![4, 4]
private theorem baseWords : ∀ b i j l, baseValues b i * baseValues b j * baseValues b l = 0 :=
  by decide
private theorem selectedWords :
    ∀ b i j l, selectedValues b i * selectedValues b j * selectedValues b l = 0 := by decide
private theorem omitWords : ∀ i j l, omitValues i * omitValues j * omitValues l = 0 := by decide
private theorem selectedCompat : ∀ b j, first (selectedValues b j) = baseValues b j := by decide
private theorem omitCompat : ∀ j, reduction (omitValues j) = baseValues true j := by decide

private abbrev basePoint (good : Bool) := point (baseValues good) (baseWords good)
private abbrev selectedPoint (good : Bool) := point (selectedValues good) (selectedWords good)
private def sourceFactors : ∀ i, T ⟶ tuples i
  | false => selectedPoint true
  | true => point (S := Omitted) omitValues omitWords

private theorem sourceCompatible (i : Bool) :
    sourceFactors i ≫ tupleArrows i = basePoint true := by
  cases i
  · exact compatible first (selectedWords true) (baseWords true) (selectedCompat true)
  · exact compatible reduction omitWords (baseWords true) omitCompat

private def sourcePoint : T ⟶ src.pt :=
  WidePullbackCone.IsLimit.lift srcLim (basePoint true) sourceFactors sourceCompatible

private def targetPoint (J : Type) (good : Bool) : T ⟶ (tgt J).pt :=
  WidePullbackCone.IsLimit.lift (tgtLim J) (basePoint good) (fun _ ↦ selectedPoint good)
    (fun _ ↦ compatible first (selectedWords good) (baseWords good) (selectedCompat good))

private theorem targetBase (J : Type) (good : Bool) :
    targetPoint J good ≫ WidePullbackCone.base (tgt J) = basePoint good :=
  WidePullbackCone.IsLimit.lift_base (tgtLim J) _ _ _

private theorem selectionBase (J : Type) :
    selection J ≫ WidePullbackCone.base (tgt J) = WidePullbackCone.base src :=
  WidePullbackCone.IsLimit.lift_base (tgtLim J) _ _ _

private theorem sourceBase (J : Type) :
    sourcePoint ≫ selection J ≫ WidePullbackCone.base (tgt J) = basePoint true := by
  rw [selectionBase]
  exact WidePullbackCone.IsLimit.lift_base srcLim _ _ _

private theorem selectionFactor (J : Type) (j : J) :
    sourcePoint ≫ selection J ≫ WidePullbackCone.π (tgt J) j = selectedPoint true := by
  have h : selection J ≫ WidePullbackCone.π (tgt J) j = WidePullbackCone.π src false :=
    WidePullbackCone.IsLimit.lift_π (tgtLim J) _ _ _ j
  rw [h]
  exact WidePullbackCone.IsLimit.lift_π srcLim _ _ _ false

/-- The repeated target tuple has the directly assembled source point as a preimage. -/
private theorem repeated_in_range :
    targetPoint (Fin 2) true PUnit.unit ∈ Set.range (fun x ↦ selection (Fin 2) x) := by
  refine ⟨sourcePoint PUnit.unit, ?_⟩
  have h : sourcePoint ≫ selection (Fin 2) = targetPoint (Fin 2) true := by
    apply WidePullbackCone.IsLimit.hom_ext (tgtLim (Fin 2))
    · rw [Category.assoc, sourceBase, targetBase]
    · intro j
      rw [Category.assoc, selectionFactor]
      have hπ : targetPoint (Fin 2) true ≫ WidePullbackCone.π (tgt (Fin 2)) j =
          selectedPoint true :=
        WidePullbackCone.IsLimit.lift_π (tgtLim (Fin 2)) _ _ _ j
      exact hπ.symm
  exact ConcreteCategory.congr_hom h PUnit.unit

example : WidePullbackCone.base (tgt (Fin 2)) (targetPoint (Fin 2) true PUnit.unit) ∈
    Set.range (fun x ↦ tupleArrows true x) := by
  have h := (mem_range_widePullbackTupleFactorMap_iff arrows selector 2 2 src srcLim
    (tgt (Fin 2)) (tgtLim (Fin 2)) (targetPoint (Fin 2) true PUnit.unit)).mp repeated_in_range
  exact h.2 true (fun _ ↦ Bool.false_ne_true)

/-- Both occurrences of the selected factor retain the mixed value 16 modulo 32. -/
example (j : Fin 2) :
    ((sourcePoint ≫ selection (Fin 2) ≫ WidePullbackCone.π (tgt (Fin 2)) j ≫
      coord Selected 2 2 0) PUnit.unit).2 *
    ((sourcePoint ≫ selection (Fin 2) ≫ WidePullbackCone.π (tgt (Fin 2)) j ≫
      coord Selected 2 2 1) PUnit.unit).2 = 16 := by
  have read (l : Fin 2) :
      (sourcePoint ≫ selection (Fin 2) ≫ WidePullbackCone.π (tgt (Fin 2)) j ≫
        coord Selected 2 2 l) PUnit.unit = selectedValues true l := by
    let π : (tgt (Fin 2)).pt ⟶ D Selected := WidePullbackCone.π (tgt (Fin 2)) j
    let μ : src.pt ⟶ (tgt (Fin 2)).pt := selection (Fin 2)
    let c : D Selected ⟶ Selected := coord Selected 2 2 l
    have h : sourcePoint ≫ μ ≫ π ≫ c = selectedPoint true ≫ c := by
      calc
        sourcePoint ≫ μ ≫ π ≫ c = (sourcePoint ≫ μ ≫ π) ≫ c := by
          simp only [Category.assoc]
        _ = selectedPoint true ≫ c :=
          congrArg (fun a : T ⟶ D Selected ↦ a ≫ c) (selectionFactor (Fin 2) j)
    exact (ConcreteCategory.congr_hom h PUnit.unit).trans
      (point_read (selectedValues true) (selectedWords true) l)
  rw [read, read]
  decide

private theorem no_cube_lift (a : Omitted) (hc : a * a * a = 0) : reduction a ≠ 2 := by
  have finite : ∀ i : Fin 16, let z : Omitted := ZMod.finEquiv 16 i
    z * z * z = 0 → reduction z ≠ 2 := by decide
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv 16).surjective a
  exact finite i hc

private theorem omitted_obstruction (J : Type) :
    targetPoint J false PUnit.unit ∉ Set.range (fun x ↦ selection J x) := by
  rintro ⟨x, hx⟩
  change selection J x = targetPoint J false PUnit.unit at hx
  let z : T ⟶ D Omitted := ↾fun _ ↦ WidePullbackCone.π src true x
  let a : Omitted := (z ≫ coord Omitted 2 2 0) PUnit.unit
  have cube := prod_coord Omitted 2 2 z (fun _ ↦ (0 : Fin 2))
  rw [Fin.prod_univ_three] at cube
  have hc : a * a * a = 0 := ConcreteCategory.congr_hom cube PUnit.unit
  have hbase : WidePullbackCone.base src x = basePoint false PUnit.unit := by
    calc
      WidePullbackCone.base src x = WidePullbackCone.base (tgt J) (selection J x) :=
        (ConcreteCategory.congr_hom (selectionBase J) x).symm
      _ = basePoint false PUnit.unit := by
        rw [hx]
        exact ConcreteCategory.congr_hom (targetBase J false) PUnit.unit
  have hz : z ≫ map 2 2 (internalMap reduction) = basePoint false :=
    ConcreteCategory.hom_ext _ _ (fun _ ↦
      (ConcreteCategory.congr_hom (WidePullbackCone.condition src true) x).trans hbase)
  have hcoord := congrArg (fun v : T ⟶ D Base ↦ (v ≫ coord Base 2 2 0) PUnit.unit) hz
  change ((z ≫ map 2 2 (internalMap reduction)) ≫ coord Base 2 2 0) PUnit.unit =
    (basePoint false ≫ coord Base 2 2 0) PUnit.unit at hcoord
  rw [Category.assoc, map_coord, ← Category.assoc, point_read] at hcoord
  exact no_cube_lift a hc hcoord

/-- Ordinary surjectivity does not remove the obstruction from the omitted factor. -/
example : Function.Surjective reduction ∧
    targetPoint (Fin 2) false PUnit.unit ∉ Set.range (fun x ↦ selection (Fin 2) x) :=
  ⟨ZMod.castHom_surjective (by decide : 8 ∣ 16), omitted_obstruction (Fin 2)⟩

/-- The actual empty selection retains the nonzero base coordinates. -/
example (j : Fin 2) :
    (sourcePoint ≫ selection Empty ≫ WidePullbackCone.base (tgt Empty) ≫ coord Base 2 2 j)
      PUnit.unit = 4 := by
  rw [← Category.assoc (selection Empty), ← Category.assoc sourcePoint, sourceBase, point_read]
  fin_cases j <;> decide

example : targetPoint Empty false PUnit.unit ∉ Set.range (fun x ↦ selection Empty x) :=
  omitted_obstruction Empty

private def alternateValues : Fin 2 → Selected := ![(4, 4), (4, 20)]
private theorem alternateWords :
    ∀ i j l, alternateValues i * alternateValues j * alternateValues l = 0 := by decide
private theorem alternateCompat : ∀ j, first (alternateValues j) = baseValues true j := by decide

private def distinctFactors (j : Fin 2) : T ⟶ tuples (selector j) :=
  if j = 0 then selectedPoint true else point (S := Selected) alternateValues alternateWords

private theorem distinctCompatible (j : Fin 2) :
    distinctFactors j ≫ tupleArrows (selector j) = basePoint true := by
  by_cases h : j = 0
  · have hval : distinctFactors j = selectedPoint true := ite_eq_left h
    rw [hval]
    exact compatible first (selectedWords true) (baseWords true) (selectedCompat true)
  · have hval : distinctFactors j = point (S := Selected) alternateValues alternateWords :=
      ite_eq_right h
    rw [hval]
    exact compatible first alternateWords (baseWords true) alternateCompat

private def distinctTarget : T ⟶ (tgt (Fin 2)).pt :=
  WidePullbackCone.IsLimit.lift (tgtLim (Fin 2)) (basePoint true) distinctFactors distinctCompatible

/-- Distinct target lifts over the good base cannot be the two copies of one source factor. -/
example : distinctTarget PUnit.unit ∉ Set.range (fun x ↦ selection (Fin 2) x) := by
  rintro ⟨x, hx⟩
  change selection (Fin 2) x = distinctTarget PUnit.unit at hx
  have h (j : Fin 2) :
      WidePullbackCone.π (tgt (Fin 2)) j (distinctTarget PUnit.unit) =
        WidePullbackCone.π src false x := by
    rw [← hx]
    have hπ : selection (Fin 2) ≫ WidePullbackCone.π (tgt (Fin 2)) j =
        WidePullbackCone.π src false :=
      WidePullbackCone.IsLimit.lift_π (tgtLim (Fin 2)) _ _ _ j
    exact ConcreteCategory.congr_hom hπ x
  have rd (j : Fin 2) :
      WidePullbackCone.π (tgt (Fin 2)) j (distinctTarget PUnit.unit) =
        distinctFactors j PUnit.unit := by
    exact ConcreteCategory.congr_hom
      (WidePullbackCone.IsLimit.lift_π (tgtLim (Fin 2)) (basePoint true)
        distinctFactors distinctCompatible j) PUnit.unit
  have hcoord := congrArg (fun a : D Selected ↦ (coord Selected 2 2 1 a).2)
    ((rd 0).symm.trans ((h 0).trans ((h 1).symm.trans (rd 1))))
  have hzero : distinctFactors 0 = selectedPoint true := ite_eq_left rfl
  have hone : distinctFactors 1 = point (S := Selected) alternateValues alternateWords :=
    ite_eq_right (by decide)
  rw [hzero, hone] at hcoord
  change ((selectedPoint true ≫ coord Selected 2 2 1) PUnit.unit).2 =
    ((point alternateValues alternateWords ≫ coord Selected 2 2 1) PUnit.unit).2 at hcoord
  rw [point_read, point_read] at hcoord
  exact (by decide : (12 : ZMod 32) ≠ 20) hcoord

end HigherTupleWidePullbackFactorImageTests
