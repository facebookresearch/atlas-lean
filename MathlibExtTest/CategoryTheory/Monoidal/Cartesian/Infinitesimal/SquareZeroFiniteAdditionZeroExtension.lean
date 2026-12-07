/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroFiniteAdditionZeroExtension
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.FinCases

/-!
# Inserting two zero points into a square-zero disk sum

In the iterated integer dual numbers, insert zero points between the coordinates of
`(2ε, 3η, -2ε)` and of `(2ε, 3η, 4ε)`. The two native admitted sums of the first tuple
both read `3η`; the other tuple has mixed coefficient `36` before and after insertion.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped AddMonObj CommRingObj RingObj DualNumber

namespace SquareZeroFiniteAdditionZeroExtensionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := DualNumber ℤ
private abbrev R := DualNumber A
private abbrev D := firstOrderInfinitesimals R
private abbrev T := 𝟙_ Type

private def epsilon (n : ℤ) : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr n : A)
private def eta (n : ℤ) : R := TrivSqZeroExt.inr (TrivSqZeroExt.inl n : A)

private theorem epsilon_sq (n : ℤ) : epsilon n * epsilon n = 0 := by
  rw [epsilon, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero]

private theorem eta_sq (n : ℤ) : eta n * eta n = 0 := TrivSqZeroExt.inr_mul_inr A _ _

private def disk (a : R) (h : a * a = 0) : D :=
  firstOrderInfinitesimals.lift (T := T) (↾fun _ ↦ a)
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ h)) PUnit.unit

private theorem disk_coord (a : R) (h : a * a = 0) : ι R (disk a h) = a := by
  let g : T ⟶ R := ↾fun _ ↦ a
  have hg : g * g = 0 := ConcreteCategory.hom_ext _ _ (fun _ ↦ h)
  exact congrArg (fun f : T ⟶ R ↦ f PUnit.unit) (lift_ι g hg)

private def labels : Fin 3 ↪ Fin 5 where
  toFun := ![0, 2, 4]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem outsideOne : (1 : Fin 5) ∉ Set.range labels := by
  rintro ⟨i, hi⟩
  fin_cases i <;> revert hi <;> decide

private theorem outsideThree : (3 : Fin 5) ∉ Set.range labels := by
  rintro ⟨i, hi⟩
  fin_cases i <;> revert hi <;> decide

private abbrev diskProduct (J : Type) := Types.productLimitCone (fun _ : J ↦ D)
private abbrev sourceFan : Fan (fun _ : Fin 3 ↦ D) := (diskProduct (Fin 3)).cone
private abbrev targetFan : Fan (fun _ : Fin 5 ↦ D) := (diskProduct (Fin 5)).cone
private abbrev e (n : ℤ) : D := disk (epsilon n) (epsilon_sq n)
private abbrev f : D := disk (eta 3) (eta_sq 3)
private abbrev o : D := zero R PUnit.unit

private theorem zero_coord : ι R o = 0 :=
  congrArg (fun g : T ⟶ R ↦ g PUnit.unit) (zero_ι R)

private def sourceTuple (n : ℤ) : Fin 3 → D := ![e 2, f, e n]
private def targetTuple (n : ℤ) : Fin 5 → D := ![e 2, o, f, o, e n]
private def sourceInput (n : ℤ) : T ⟶ sourceFan.pt := ↾fun _ ↦ sourceTuple n
private def targetInput (n : ℤ) : T ⟶ targetFan.pt := ↾fun _ ↦ targetTuple n

private abbrev extension : sourceFan.pt ⟶ targetFan.pt :=
  zeroExtendDiskTuple R labels sourceFan (diskProduct (Fin 5)).isLimit

private theorem extension_input (n : ℤ) : sourceInput n ≫ extension = targetInput n := by
  apply Fan.IsLimit.hom_ext (diskProduct (Fin 5)).isLimit
  intro j
  rw [Category.assoc]
  unfold extension
  fin_cases j
  · change sourceInput n ≫ (zeroExtendDiskTuple R labels sourceFan _ ≫
      targetFan.proj (labels 0)) = _
    rw [zeroExtendDiskTuple, Fan.IsLimit.fac, labels.injective.extend_apply]
    rfl
  · change sourceInput n ≫ (zeroExtendDiskTuple R labels sourceFan _ ≫ targetFan.proj 1) = _
    rw [zeroExtendDiskTuple, Fan.IsLimit.fac, Function.extend_apply' _ _ _ outsideOne]
    rfl
  · change sourceInput n ≫ (zeroExtendDiskTuple R labels sourceFan _ ≫
      targetFan.proj (labels 1)) = _
    rw [zeroExtendDiskTuple, Fan.IsLimit.fac, labels.injective.extend_apply]
    rfl
  · change sourceInput n ≫ (zeroExtendDiskTuple R labels sourceFan _ ≫ targetFan.proj 3) = _
    rw [zeroExtendDiskTuple, Fan.IsLimit.fac, Function.extend_apply' _ _ _ outsideThree]
    rfl
  · change sourceInput n ≫ (zeroExtendDiskTuple R labels sourceFan _ ≫
      targetFan.proj (labels 2)) = _
    rw [zeroExtendDiskTuple, Fan.IsLimit.fac, labels.injective.extend_apply]
    rfl

private def evaluate {J : Type} (u : J → D) : ((diskProduct J).cone.pt ⟶ R) →+ R where
  toFun g := g u
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evalSum {J : Type} [Fintype J] (u : J → D) :
    finiteCarrierSum R (diskProduct J).cone u = ∑ j, ι R (u j) := by
  change evaluate u (finiteCarrierSum R (diskProduct J).cone) = _
  rw [finiteCarrierSum, map_sum]
  rfl

private theorem source_sum (n : ℤ) :
    finiteCarrierSum R sourceFan (sourceTuple n) = epsilon 2 + eta 3 + epsilon n := by
  rw [evalSum, Fin.sum_univ_three]
  change ι R (e 2) + ι R f + ι R (e n) = _
  rw [disk_coord, disk_coord, disk_coord]

private theorem target_sum (n : ℤ) :
    finiteCarrierSum R targetFan (targetTuple n) = epsilon 2 + eta 3 + epsilon n := by
  rw [evalSum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ι R (e 2) + (ι R o + (ι R f + (ι R o + (ι R (e n) + 0)))) = _
  rw [disk_coord, disk_coord, disk_coord, zero_coord]
  simp only [zero_add, add_zero, add_assoc]

private theorem cancelling_sum : epsilon 2 + eta 3 + epsilon (-2) = eta 3 := rfl

private theorem evalNativeMixed {J : Type} [Fintype J] [DecidableEq J]
    (p : T ⟶ (diskProduct J).cone.pt) :
    (p ≫ finiteMixedSum R (diskProduct J).cone) PUnit.unit =
      finiteCarrierSum R (diskProduct J).cone (p PUnit.unit) *
        finiteCarrierSum R (diskProduct J).cone (p PUnit.unit) :=
  congrArg (fun g : T ⟶ R ↦ g PUnit.unit)
    (comp_finiteCarrierSum_mul_self R (diskProduct J).cone p).symm

private theorem source_admitted : sourceInput (-2) ≫ finiteMixedSum R sourceFan = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [evalNativeMixed]
  change finiteCarrierSum R sourceFan (sourceTuple (-2)) *
    finiteCarrierSum R sourceFan (sourceTuple (-2)) = 0
  simp only [source_sum, cancelling_sum, eta_sq]

private theorem target_admitted : targetInput (-2) ≫ finiteMixedSum R targetFan = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [evalNativeMixed]
  change finiteCarrierSum R targetFan (targetTuple (-2)) *
    finiteCarrierSum R targetFan (targetTuple (-2)) = 0
  simp only [target_sum, cancelling_sum, eta_sq]

private def nativeLift {J : Type} [Fintype J] [DecidableEq J]
    (p : T ⟶ (diskProduct J).cone.pt) (hp : p ≫ finiteMixedSum R (diskProduct J).cone = 0) :
    T ⟶ finiteAdditionDomain R (diskProduct J).cone :=
  pullback.lift p (toUnit T) (by rw [hp, AddMonObj.comp_zero])

private theorem nativeLift_input {J : Type} [Fintype J] [DecidableEq J]
    (p : T ⟶ (diskProduct J).cone.pt) (hp : p ≫ finiteMixedSum R (diskProduct J).cone = 0) :
    nativeLift p hp ≫ finiteAdditionInput R (diskProduct J).cone = p :=
  pullback.lift_fst _ _ _

private theorem nativeLift_output_coord {J : Type} [Fintype J] [DecidableEq J]
    (p : T ⟶ (diskProduct J).cone.pt) (hp : p ≫ finiteMixedSum R (diskProduct J).cone = 0) :
    (nativeLift p hp ≫ finiteAddition R (diskProduct J).cone ≫ ι R) PUnit.unit =
      finiteCarrierSum R (diskProduct J).cone (p PUnit.unit) := by
  rw [finiteAddition_ι, ← Category.assoc, nativeLift_input]
  rfl

/-- Both lifts use their own native pullbacks; the second input is the actual zero extension. -/
example :
    nativeLift (sourceInput (-2)) source_admitted ≫ finiteAdditionInput R sourceFan =
      sourceInput (-2) ∧
    nativeLift (targetInput (-2)) target_admitted ≫ finiteAdditionInput R targetFan =
      sourceInput (-2) ≫ extension :=
  ⟨nativeLift_input _ _, (nativeLift_input _ _).trans (extension_input _).symm⟩

/-- The two native additions both have carrier coordinate `3η`. -/
example :
    (nativeLift (sourceInput (-2)) source_admitted ≫ finiteAddition R sourceFan ≫ ι R)
      PUnit.unit = eta 3 ∧
    (nativeLift (targetInput (-2)) target_admitted ≫ finiteAddition R targetFan ≫ ι R)
      PUnit.unit = eta 3 := by
  constructor
  · rw [nativeLift_output_coord]
    exact (source_sum (-2)).trans cancelling_sum
  · rw [nativeLift_output_coord]
    exact (target_sum (-2)).trans cancelling_sum

private abbrev admittedSource : T ⟶ finiteAdditionDomain R sourceFan :=
  nativeLift (sourceInput (-2)) source_admitted

private abbrev domainExtension : finiteAdditionDomain R sourceFan ⟶
    finiteAdditionDomain R targetFan :=
  zeroExtendFiniteAddition R labels sourceFan (diskProduct (Fin 5)).isLimit

/-- The domain lift of the admitted source has the literal five target disk coordinates. -/
example : (admittedSource ≫ domainExtension ≫ finiteAdditionInput R targetFan) PUnit.unit =
    ![e 2, o, f, o, e (-2)] := by
  have h : domainExtension ≫ finiteAdditionInput R targetFan =
      finiteAdditionInput R sourceFan ≫ extension := by
    unfold domainExtension zeroExtendFiniteAddition
    exact (finiteAddition_isPullback R targetFan).lift_fst _ _ _
  rw [h, ← Category.assoc, nativeLift_input, extension_input]
  rfl

/-- The actual extended partial addition is the disk point with coordinate `3η`. -/
example : admittedSource ≫ (domainExtension ≫ finiteAddition R targetFan) =
    (↾fun _ ↦ f : T ⟶ D) := by
  have h : domainExtension ≫ finiteAddition R targetFan = finiteAddition R sourceFan := by
    unfold domainExtension zeroExtendFiniteAddition
    exact (finiteAddition_isPullback R targetFan).lift_snd _ _ _
  rw [h]
  apply firstOrderInfinitesimals.hom_ext
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Category.assoc]
  change (admittedSource ≫ finiteAddition R sourceFan ≫ ι R) PUnit.unit = ι R f
  rw [nativeLift_output_coord, disk_coord]
  exact (source_sum (-2)).trans cancelling_sum

/-- The comparison square identifies the transport with the independently admitted target. -/
example : admittedSource ≫ domainExtension = nativeLift (targetInput (-2)) target_admitted := by
  have hsquare : IsPullback (finiteAdditionInput R sourceFan) domainExtension
      extension (finiteAdditionInput R targetFan) :=
    zeroExtendFiniteAddition_isPullback R labels sourceFan (diskProduct (Fin 5)).isLimit
  apply pullback.hom_ext
  · rw [Category.assoc, ← hsquare.w, ← Category.assoc, nativeLift_input, extension_input,
      nativeLift_input]
  · exact toUnit_unique _ _

private theorem source_obstruction :
    ((sourceInput 4 ≫ finiteMixedSum R sourceFan) PUnit.unit).snd.snd = 36 := by
  rw [evalNativeMixed]
  change (finiteCarrierSum R sourceFan (sourceTuple 4) *
    finiteCarrierSum R sourceFan (sourceTuple 4)).snd.snd = 36
  rw [source_sum]
  rfl

private theorem target_obstruction :
    ((targetInput 4 ≫ finiteMixedSum R targetFan) PUnit.unit).snd.snd = 36 := by
  rw [evalNativeMixed]
  change (finiteCarrierSum R targetFan (targetTuple 4) *
    finiteCarrierSum R targetFan (targetTuple 4)).snd.snd = 36
  rw [target_sum]
  rfl

private theorem noNativeLift {J : Type} [Fintype J] [DecidableEq J]
    (p : T ⟶ (diskProduct J).cone.pt)
    (hp : ((p ≫ finiteMixedSum R (diskProduct J).cone) PUnit.unit).snd.snd = 36) :
    ¬ ∃ q : T ⟶ finiteAdditionDomain R (diskProduct J).cone,
      q ≫ finiteAdditionInput R (diskProduct J).cone = p := by
  rintro ⟨q, rfl⟩
  have h : (q ≫ finiteAdditionInput R (diskProduct J).cone) ≫
      finiteMixedSum R (diskProduct J).cone = 0 := by
    rw [Category.assoc, finiteAdditionInput, pullback.condition, AddMonObj.comp_zero,
      AddMonObj.comp_zero]
  exact (by decide : (36 : ℤ) ≠ 0) (hp.symm.trans
    (congrArg (fun g : T ⟶ R ↦ (g PUnit.unit).snd.snd) h))

/-- The nonzero mixed coefficient excludes a native lift on either side of zero extension. -/
example :
    (¬ ∃ q : T ⟶ finiteAdditionDomain R sourceFan,
      q ≫ finiteAdditionInput R sourceFan = sourceInput 4) ∧
    (¬ ∃ q : T ⟶ finiteAdditionDomain R targetFan,
      q ≫ finiteAdditionInput R targetFan = sourceInput 4 ≫ extension) := by
  rw [extension_input]
  exact ⟨noNativeLift _ source_obstruction, noNativeLift _ target_obstruction⟩

end SquareZeroFiniteAdditionZeroExtensionTest
