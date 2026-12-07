/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroFiniteAdditionReindex
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.FinCases

/-!
# Cyclic reindexing of native finite disk sums

A three-cycle takes `(2ε, 3η, -2ε)` to `(-2ε, 2ε, 3η)`. Both tuples admit a sum with
coordinate `3η`. Replacing `-2ε` by `4ε` produces mixed coefficient `36` in each ordering.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped AddMonObj CommRingObj RingObj DualNumber

namespace SquareZeroFiniteAdditionReindexTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := DualNumber ℤ
private abbrev R := DualNumber A
private abbrev D := firstOrderInfinitesimals R
private abbrev T := 𝟙_ Type

private def epsilon (n : ℤ) : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr n : A)
private def eta : R := TrivSqZeroExt.inr (TrivSqZeroExt.inl (3 : ℤ) : A)

private theorem epsilon_sq (n : ℤ) : epsilon n * epsilon n = 0 := by
  rw [epsilon, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero]

private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr A _ _

private def disk (a : R) (h : a * a = 0) : D :=
  firstOrderInfinitesimals.lift (T := T) (↾fun _ ↦ a)
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ h)) PUnit.unit

private theorem disk_coord (a : R) (h : a * a = 0) : ι R (disk a h) = a := by
  let g : T ⟶ R := ↾fun _ ↦ a
  have hg : g * g = 0 := ConcreteCategory.hom_ext _ _ (fun _ ↦ h)
  exact congrArg (fun f : T ⟶ R ↦ f PUnit.unit) (lift_ι g hg)

private abbrev e (n : ℤ) : D := disk (epsilon n) (epsilon_sq n)
private abbrev f : D := disk eta eta_sq

private def cycle : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

private abbrev product := Types.productLimitCone (fun _ : Fin 3 ↦ D)
private abbrev fan : Fan (fun _ : Fin 3 ↦ D) := product.cone
private abbrev domain := finiteAdditionDomain R fan
private abbrev proj := finiteAdditionInput R fan
private abbrev iso := finiteAdditionReindexIso R cycle product.isLimit product.isLimit

private def original (n : ℤ) : T ⟶ fan.pt := ↾fun _ ↦ ![e 2, f, e n]
private def rotated (n : ℤ) : T ⟶ fan.pt := ↾fun _ ↦ ![e n, e 2, f]

private theorem forwardTuple (n : ℤ) :
    original n ≫ Fan.IsLimit.lift product.isLimit (fun j ↦ fan.proj (cycle.symm j)) =
      rotated n := by
  apply Fan.IsLimit.hom_ext product.isLimit
  intro j
  rw [Category.assoc, Fan.IsLimit.fac]
  fin_cases j <;> rfl

private theorem backwardTuple (n : ℤ) :
    rotated n ≫ Fan.IsLimit.lift product.isLimit (fun i ↦ fan.proj (cycle i)) = original n := by
  apply Fan.IsLimit.hom_ext product.isLimit
  intro i
  rw [Category.assoc, Fan.IsLimit.fac]
  fin_cases i <;> rfl

private def eval (u : fan.pt) : (fan.pt ⟶ R) →+ R where
  toFun g := g u
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evalSum (u : fan.pt) : finiteCarrierSum R fan u = ∑ i, ι R (u i) := by
  change eval u (finiteCarrierSum R fan) = _
  rw [finiteCarrierSum, map_sum]
  rfl

private theorem original_sum (n : ℤ) :
    finiteCarrierSum R fan (original n PUnit.unit) = epsilon 2 + eta + epsilon n := by
  rw [evalSum, Fin.sum_univ_three]
  change ι R (e 2) + ι R f + ι R (e n) = _
  rw [disk_coord, disk_coord, disk_coord]

private theorem rotated_sum (n : ℤ) :
    finiteCarrierSum R fan (rotated n PUnit.unit) = epsilon n + epsilon 2 + eta := by
  rw [evalSum, Fin.sum_univ_three]
  change ι R (e n) + ι R (e 2) + ι R f = _
  rw [disk_coord, disk_coord, disk_coord]

private theorem mixedAt (p : T ⟶ fan.pt) :
    (p ≫ finiteMixedSum R fan) PUnit.unit =
      finiteCarrierSum R fan (p PUnit.unit) * finiteCarrierSum R fan (p PUnit.unit) :=
  congrArg (fun g : T ⟶ R ↦ g PUnit.unit) (comp_finiteCarrierSum_mul_self R fan p).symm

private theorem admitted (p : T ⟶ fan.pt)
    (hp : finiteCarrierSum R fan (p PUnit.unit) = eta) : p ≫ finiteMixedSum R fan = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  simp only [mixedAt, hp]
  exact eta_sq

private def nativeLift (p : T ⟶ fan.pt)
    (hp : p ≫ finiteMixedSum R fan = 0) : T ⟶ domain :=
  pullback.lift p (toUnit T) (by rw [hp, AddMonObj.comp_zero])

private abbrev originalLift : T ⟶ domain :=
  nativeLift (original (-2)) (admitted _ ((original_sum (-2)).trans (by rfl)))
private abbrev rotatedLift : T ⟶ domain :=
  nativeLift (rotated (-2)) (admitted _ ((rotated_sum (-2)).trans (by rfl)))

private theorem nativeLift_input (p : T ⟶ fan.pt) (hp : p ≫ finiteMixedSum R fan = 0) :
    nativeLift p hp ≫ proj = p := pullback.lift_fst _ _ _

private theorem nativeLift_sum (p : T ⟶ fan.pt) (hp : p ≫ finiteMixedSum R fan = 0) :
    (nativeLift p hp ≫ finiteAddition R fan ≫ ι R) PUnit.unit =
      finiteCarrierSum R fan (p PUnit.unit) := by
  rw [finiteAddition_ι, ← Category.assoc, nativeLift_input]
  rfl

/-- Directly projecting the two native comparison lifts gives two different cyclic orders. -/
example : (originalLift ≫ iso.hom ≫ proj) PUnit.unit = ![e (-2), e 2, f] ∧
    (rotatedLift ≫ iso.inv ≫ proj) PUnit.unit = ![e 2, f, e (-2)] := by
  have hh : iso.hom ≫ proj =
      proj ≫ Fan.IsLimit.lift product.isLimit (fun j ↦ fan.proj (cycle.symm j)) := by
    unfold iso finiteAdditionReindexIso
    exact (finiteAddition_isPullback R fan).lift_fst _ _ _
  have hi : iso.inv ≫ proj =
      proj ≫ Fan.IsLimit.lift product.isLimit (fun i ↦ fan.proj (cycle i)) := by
    unfold iso finiteAdditionReindexIso
    exact (finiteAddition_isPullback R fan).lift_fst _ _ _
  constructor
  · rw [hh, ← Category.assoc, nativeLift_input, forwardTuple]
    rfl
  · rw [hi, ← Category.assoc, nativeLift_input, backwardTuple]
    rfl

/-- Both partial additions are read from the original lift projections. -/
example :
    (originalLift ≫ (iso.hom ≫ finiteAddition R fan) ≫ ι R) PUnit.unit = eta ∧
    (rotatedLift ≫ (iso.inv ≫ finiteAddition R fan) ≫ ι R) PUnit.unit = eta := by
  have hh : iso.hom ≫ finiteAddition R fan = finiteAddition R fan := by
    unfold iso finiteAdditionReindexIso
    exact (finiteAddition_isPullback R fan).lift_snd _ _ _
  have hi : iso.inv ≫ finiteAddition R fan = finiteAddition R fan := by
    unfold iso finiteAdditionReindexIso
    exact (finiteAddition_isPullback R fan).lift_snd _ _ _
  constructor
  · rw [hh, nativeLift_sum, original_sum]
    rfl
  · rw [hi, nativeLift_sum, rotated_sum]
    rfl

/-- The forward projection law identifies the transport with the independently admitted tuple. -/
example : originalLift ≫ iso.hom = rotatedLift := by
  have h := (finiteAdditionReindexIso_hom_projections R cycle product.isLimit product.isLimit).1
  apply pullback.hom_ext
  · rw [Category.assoc, h, ← Category.assoc, nativeLift_input, forwardTuple, nativeLift_input]
  · exact toUnit_unique _ _

private theorem noLift (p : T ⟶ fan.pt)
    (hp : ((p ≫ finiteMixedSum R fan) PUnit.unit).snd.snd = 36) :
    ¬ ∃ a : T ⟶ domain, a ≫ proj = p := by
  rintro ⟨a, rfl⟩
  have h : (a ≫ proj) ≫ finiteMixedSum R fan = 0 := by
    rw [Category.assoc, proj, finiteAdditionInput, pullback.condition, AddMonObj.comp_zero,
      AddMonObj.comp_zero]
  exact (by decide : (36 : ℤ) ≠ 0) (hp.symm.trans
    (congrArg (fun g : T ⟶ R ↦ (g PUnit.unit).snd.snd) h))

/-- The two independent mixed coefficient computations exclude both native lifts. -/
example : (¬ ∃ a : T ⟶ domain, a ≫ proj = original 4) ∧
    (¬ ∃ a : T ⟶ domain, a ≫ proj = rotated 4) := by
  constructor
  · apply noLift
    rw [mixedAt, original_sum]
    rfl
  · apply noLift
    rw [mixedAt, rotated_sum]
    rfl

end SquareZeroFiniteAdditionReindexTest
