/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroGroupedAddition
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.RingTheory.DualNumber

/-!
# Two admitted blocks with and without outer admission

Individually admitted blocks `(ε,2ε)` and `(3ε,4ε)` sum to `10ε`, both directly
and through their block sums. Replacing the second block by `(3η,4η)` leaves both
inner admissions valid but gives mixed coefficient `42` in the two total-sum domains.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj CommRingObj RingObj DualNumber

namespace SquareZeroGroupedAdditionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := DualNumber ℤ
private abbrev R := DualNumber A
private abbrev D := firstOrderInfinitesimals R
private abbrev T := 𝟙_ Type

private def epsilon (n : ℤ) : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr n : A)
private def eta (n : ℤ) : R := TrivSqZeroExt.inr (TrivSqZeroExt.inl n : A)
private def axis (inside : Bool) (n : ℤ) : R := if inside then epsilon n else eta n

private theorem axis_mul (side : Bool) (m n : ℤ) : axis side m * axis side n = 0 := by
  cases side
  · exact TrivSqZeroExt.inr_mul_inr A _ _
  · change epsilon m * epsilon n = 0
    rw [epsilon, epsilon, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr,
      TrivSqZeroExt.inl_zero]

private def disk (side : Bool) (n : ℤ) : D :=
  firstOrderInfinitesimals.lift (T := T) (↾fun _ ↦ axis side n)
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ axis_mul side n n)) PUnit.unit

private theorem disk_coord (side : Bool) (n : ℤ) : ι R (disk side n) = axis side n := by
  let g : T ⟶ R := ↾fun _ ↦ axis side n
  have h : g * g = 0 := ConcreteCategory.hom_ext _ _ (fun _ ↦ axis_mul side n n)
  exact congrArg (fun f : T ⟶ R ↦ f PUnit.unit) (lift_ι g h)

private abbrev diskProduct (J : Type) := Types.productLimitCone (fun _ : J ↦ D)
private abbrev block := (diskProduct (Fin 2)).cone
private abbrev inner := fun _ : Fin 2 ↦ block
private abbrev outer := (diskProduct (Fin 2)).cone
private abbrev flat := (diskProduct (Σ _ : Fin 2, Fin 2)).cone
private abbrev admitted : Fan (fun b : Fin 2 ↦ finiteAdditionDomain R (inner b)) :=
  (Types.productLimitCone (fun b : Fin 2 ↦ finiteAdditionDomain R (inner b))).cone

private def ev {J : Type} (u : (diskProduct J).cone.pt) :
    ((diskProduct J).cone.pt ⟶ R) →+* R where
  toFun g := g u
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem evalSum {J : Type} [Fintype J] (u : J → D) :
    finiteCarrierSum R (diskProduct J).cone u = ∑ j, ι R (u j) := by
  change ev u (finiteCarrierSum R (diskProduct J).cone) = _
  rw [finiteCarrierSum, map_sum]
  rfl

private theorem evalMixed {J : Type} [Fintype J] [DecidableEq J] (u : J → D) :
    finiteMixedSum R (diskProduct J).cone u =
      ∑ i, ∑ j, if i = j then 0 else ι R (u i) * ι R (u j) := by
  change ev u (finiteMixedSum R (diskProduct J).cone) = _
  rw [finiteMixedSum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split
  · exact map_zero (ev u)
  · exact map_mul (ev u) _ _

private def raw (side : Bool) (m n : ℤ) : Fin 2 → D := ![disk side m, disk side n]

private theorem raw₀ (side : Bool) (m n : ℤ) : ι R (raw side m n 0) = axis side m :=
  disk_coord _ _
private theorem raw₁ (side : Bool) (m n : ℤ) : ι R (raw side m n 1) = axis side n :=
  disk_coord _ _

private def blockLift (side : Bool) (m n : ℤ) : T ⟶ finiteAdditionDomain R block :=
  pullback.lift (↾fun _ ↦ raw side m n) (toUnit T) (by
    apply ConcreteCategory.hom_ext
    intro t
    change finiteMixedSum R block (raw side m n) = 0
    rw [evalMixed]
    simp [Fin.sum_univ_two, raw₀, raw₁, axis_mul])

private theorem blockInput (side : Bool) (m n : ℤ) :
    blockLift side m n ≫ finiteAdditionInput R block = ↾fun _ ↦ raw side m n :=
  pullback.lift_fst _ _ _

private theorem blockOutput (side : Bool) (m n : ℤ) :
    (blockLift side m n ≫ finiteAddition R block ≫ ι R) PUnit.unit =
      axis side m + axis side n := by
  unfold finiteAddition
  rw [lift_ι, ← Category.assoc, blockInput]
  change finiteCarrierSum R block (raw side m n) = _
  rw [evalSum, Fin.sum_univ_two, raw₀, raw₁]

private def family (sameAxis : Bool) : T ⟶ admitted.pt :=
  ↾fun t ↦ ![blockLift true 1 2 t, blockLift sameAxis 3 4 t]

private def grouped (sameAxis : Bool) : T ⟶ outer.pt :=
  family sameAxis ≫ groupDiskBlocks R inner admitted (diskProduct (Fin 2)).isLimit

private def flattened (sameAxis : Bool) : T ⟶ flat.pt :=
  family sameAxis ≫ flattenDiskBlocks R inner admitted (diskProduct (Σ _ : Fin 2, Fin 2)).isLimit

private theorem group₀ (b : Bool) :
    ι R (grouped b PUnit.unit 0) = axis true 1 + axis true 2 := blockOutput true 1 2

private theorem group₁ (b : Bool) :
    ι R (grouped b PUnit.unit 1) = axis b 3 + axis b 4 := blockOutput b 3 4

private theorem flat₀ (b : Bool) (j : Fin 2) :
    flattened b PUnit.unit ⟨0, j⟩ = raw true 1 2 j :=
  congrArg (fun f : T ⟶ block.pt ↦ f PUnit.unit j) (blockInput true 1 2)

private theorem flat₁ (b : Bool) (j : Fin 2) :
    flattened b PUnit.unit ⟨1, j⟩ = raw b 3 4 j :=
  congrArg (fun f : T ⟶ block.pt ↦ f PUnit.unit j) (blockInput b 3 4)

private theorem groupGood : grouped true ≫ finiteMixedSum R outer = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  change finiteMixedSum R outer (grouped true PUnit.unit) = 0
  rw [evalMixed (J := Fin 2) (grouped true PUnit.unit)]
  simp only [Fin.sum_univ_two, group₀, group₁]
  rfl

private theorem flatGood : flattened true ≫ finiteMixedSum R flat = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  change finiteMixedSum R flat (flattened true PUnit.unit) = 0
  rw [evalMixed (J := Σ _ : Fin 2, Fin 2) (flattened true PUnit.unit)]
  simp only [Fintype.sum_sigma, Fin.sum_univ_two, flat₀, flat₁, raw₀, raw₁]
  rfl

private def groupedLift : T ⟶ finiteAdditionDomain R outer :=
  pullback.lift (grouped true) (toUnit T) (by rw [groupGood, AddMonObj.comp_zero])

private def flattenedLift : T ⟶ finiteAdditionDomain R flat :=
  pullback.lift (flattened true) (toUnit T) (by rw [flatGood, AddMonObj.comp_zero])

private abbrev groupMap := groupDiskBlocks R inner admitted (diskProduct (Fin 2)).isLimit
private abbrev outerInput := finiteAdditionInput R outer

private def restrictedLift : T ⟶ pullback groupMap outerInput :=
  pullback.lift (family true) groupedLift (by
    unfold groupedLift
    exact (pullback.lift_fst _ _ _).symm)

example : restrictedLift ≫ pullback.fst groupMap outerInput = family true :=
  pullback.lift_fst _ _ _

example : (restrictedLift ≫ pullback.snd groupMap outerInput ≫ finiteAddition R outer ≫ ι R)
    PUnit.unit = epsilon 10 := by
  have h : restrictedLift ≫ pullback.snd groupMap outerInput = groupedLift :=
    pullback.lift_snd _ _ _
  rw [← Category.assoc restrictedLift, h]
  unfold groupedLift finiteAddition
  rw [lift_ι, pullback.lift_fst_assoc]
  change finiteCarrierSum R outer (grouped true PUnit.unit) = _
  rw [evalSum (J := Fin 2) (grouped true PUnit.unit), Fin.sum_univ_two, group₀, group₁]
  rfl

example : (flattenedLift ≫ finiteAddition R flat ≫ ι R) PUnit.unit = epsilon 10 := by
  unfold finiteAddition flattenedLift
  rw [lift_ι, pullback.lift_fst_assoc]
  change finiteCarrierSum R flat (flattened true PUnit.unit) = _
  rw [evalSum (J := Σ _ : Fin 2, Fin 2) (flattened true PUnit.unit), Fintype.sum_sigma]
  simp only [Fin.sum_univ_two, flat₀, flat₁, raw₀, raw₁]
  rfl

private theorem groupBad : (finiteMixedSum R outer (grouped false PUnit.unit)).snd.snd = 42 := by
  rw [evalMixed (J := Fin 2) (grouped false PUnit.unit)]
  simp only [Fin.sum_univ_two, group₀, group₁]
  rfl

private theorem flatBad : (finiteMixedSum R flat (flattened false PUnit.unit)).snd.snd = 42 := by
  rw [evalMixed (J := Σ _ : Fin 2, Fin 2) (flattened false PUnit.unit)]
  simp only [Fintype.sum_sigma, Fin.sum_univ_two, flat₀, flat₁, raw₀, raw₁]
  rfl

private theorem excluded {J : Type} [Fintype J] [DecidableEq J] (p : T ⟶ (diskProduct J).cone.pt)
    (h : (finiteMixedSum R (diskProduct J).cone (p PUnit.unit)).snd.snd = 42) :
    ¬ ∃ q : T ⟶ finiteAdditionDomain R (diskProduct J).cone,
      q ≫ finiteAdditionInput R (diskProduct J).cone = p := by
  rintro ⟨q, hq⟩
  have hz : p ≫ finiteMixedSum R (diskProduct J).cone = 0 := by
    rw [← hq, Category.assoc]
    simp only [finiteAdditionInput, pullback.condition, AddMonObj.comp_zero]
  have hf := congrArg (fun g : T ⟶ R ↦ (g PUnit.unit).snd.snd) hz
  change (finiteMixedSum R (diskProduct J).cone (p PUnit.unit)).snd.snd = 0 at hf
  exact (by decide : (42 : ℤ) ≠ 0) (h.symm.trans hf)

example : ¬ ∃ q : T ⟶ finiteAdditionDomain R outer,
    q ≫ finiteAdditionInput R outer = grouped false := excluded _ groupBad

example : ¬ ∃ q : T ⟶ finiteAdditionDomain R flat,
    q ≫ finiteAdditionInput R flat = flattened false := excluded _ flatBad

private abbrev comparison := groupDiskBlocksToFlat R inner admitted
  (diskProduct (Fin 2)).isLimit (diskProduct (Σ _ : Fin 2, Fin 2)).isLimit

private def transportedLift : T ⟶ finiteAdditionDomain R flat := restrictedLift ≫ comparison

private theorem transportedInput :
    transportedLift ≫ finiteAdditionInput R flat = flattened true := by
  have h : comparison ≫ finiteAdditionInput R flat = pullback.fst groupMap outerInput ≫
      flattenDiskBlocks R inner admitted (diskProduct (Σ _ : Fin 2, Fin 2)).isLimit := by
    unfold comparison groupDiskBlocksToFlat
    exact (finiteAddition_isPullback R flat).lift_fst _ _ _
  rw [transportedLift, Category.assoc, h, ← Category.assoc, show restrictedLift ≫
    pullback.fst groupMap outerInput = family true from pullback.lift_fst _ _ _]
  rfl

private def transportedCoord (b j : Fin 2) : R :=
  (transportedLift ≫ finiteAdditionInput R flat ≫ Fan.proj flat ⟨b, j⟩ ≫ ι R) PUnit.unit

private theorem transportedCoord_eval (b j : Fin 2) :
    transportedCoord b j = ι R (flattened true PUnit.unit ⟨b, j⟩) := by
  unfold transportedCoord
  rw [← Category.assoc transportedLift, transportedInput]
  rfl

example : transportedCoord 0 0 = epsilon 1 ∧ transportedCoord 0 1 = epsilon 2 ∧
    transportedCoord 1 0 = epsilon 3 ∧ transportedCoord 1 1 = epsilon 4 := by
  simp only [transportedCoord_eval, flat₀, flat₁, raw₀, raw₁, axis, ite_true, and_self]

example : (transportedLift ≫ finiteAddition R flat ≫ ι R) PUnit.unit = epsilon 10 := by
  unfold finiteAddition
  rw [lift_ι, ← Category.assoc transportedLift, transportedInput]
  change finiteCarrierSum R flat (flattened true PUnit.unit) = _
  rw [evalSum (J := Σ _ : Fin 2, Fin 2) (flattened true PUnit.unit), Fintype.sum_sigma]
  simp only [Fin.sum_univ_two, flat₀, flat₁, raw₀, raw₁]
  rfl

end SquareZeroGroupedAdditionTest
