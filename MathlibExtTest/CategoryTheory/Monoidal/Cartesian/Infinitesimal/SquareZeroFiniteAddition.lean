/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAdditionDomain
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroFiniteAddition
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.RingTheory.DualNumber

/-!
# Mixed terms can cancel in a finite sum

In two iterated integer dual-number extensions, the tuple `(ε,η,-ε)` admits a total
lift although neither adjacent pair is admitted. The tuple `(ε,η,ε)` has a nonzero
mixed sum and does not lift to the finite addition domain.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (toUnit lift_fst_assoc lift_snd_assoc)
open scoped AddMonObj CommRingObj RingObj DualNumber

namespace SquareZeroFiniteAdditionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := DualNumber ℤ
private abbrev R := DualNumber A
private abbrev D := firstOrderInfinitesimals R
private abbrev T := 𝟙_ Type

private def epsilon (n : ℤ) : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr n : A)
private def eta : R := TrivSqZeroExt.inr 1

private theorem epsilon_sq (n : ℤ) : epsilon n * epsilon n = 0 := by
  rw [epsilon, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero]

private def disk (a : R) (h : a * a = 0) : D :=
  firstOrderInfinitesimals.lift (T := T) (↾fun _ ↦ a)
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ h)) PUnit.unit

private theorem disk_coord (a : R) (h : a * a = 0) : ι R (disk a h) = a := by
  let g : T ⟶ R := ↾fun _ ↦ a
  have hg : g * g = 0 := ConcreteCategory.hom_ext _ _ (fun _ ↦ h)
  exact congrArg (fun f : T ⟶ R ↦ f PUnit.unit) (lift_ι g hg)

private abbrev e (n : ℤ) := disk (epsilon n) (epsilon_sq n)
private abbrev f := disk eta (TrivSqZeroExt.inr_mul_inr A _ _)
private abbrev stage : Fan (fun _ : Fin 3 ↦ D) := (Types.productLimitCone (fun _ : Fin 3 ↦ D)).cone

private def sample (n : ℤ) : stage.pt := ![e 1, f, e n]
private def input (n : ℤ) : T ⟶ stage.pt := ↾fun _ ↦ sample n

private def evaluate (u : stage.pt) : (stage.pt ⟶ R) →+* R where
  toFun g := g u
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem evalMixed (u : stage.pt) :
    finiteMixedSum R stage u =
      ∑ i : Fin 3, ∑ j : Fin 3, if i = j then 0 else ι R (u i) * ι R (u j) := by
  change evaluate u (finiteMixedSum R stage) = _
  rw [finiteMixedSum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split
  · exact map_zero (evaluate u)
  · exact map_mul (evaluate u) _ _

private theorem s₀ (n : ℤ) : ι R (sample n 0) = epsilon 1 := disk_coord _ (epsilon_sq 1)
private theorem s₁ (n : ℤ) : ι R (sample n 1) = eta :=
  disk_coord _ (TrivSqZeroExt.inr_mul_inr A _ _)
private theorem s₂ (n : ℤ) : ι R (sample n 2) = epsilon n := disk_coord _ (epsilon_sq n)

private theorem cancellingMixed : input (-1) ≫ finiteMixedSum R stage = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  change finiteMixedSum R stage (sample (-1)) = 0
  rw [evalMixed]
  simp only [Fin.sum_univ_three, s₀, s₁, s₂]
  rfl

private def admittedTotal : T ⟶ finiteAdditionDomain R stage :=
  pullback.lift (input (-1)) (toUnit T) (by rw [cancellingMixed, AddMonObj.comp_zero])

example : admittedTotal ≫ finiteAdditionInput R stage = input (-1) :=
  pullback.lift_fst _ _ _

example : finiteAddition R stage ≫ ι R = finiteAdditionInput R stage ≫ finiteCarrierSum R stage :=
  finiteAddition_ι R stage

example : (admittedTotal ≫ finiteAddition R stage ≫ ι R) PUnit.unit = eta := by
  unfold finiteAddition
  rw [lift_ι, ← Category.assoc, show admittedTotal ≫ finiteAdditionInput R stage =
    input (-1) from pullback.lift_fst _ _ _]
  change evaluate (sample (-1)) (finiteCarrierSum R stage) = eta
  rw [finiteCarrierSum, map_sum, Fin.sum_univ_three]
  change ι R (sample (-1) 0) + ι R (sample (-1) 1) + ι R (sample (-1) 2) = eta
  rw [s₀, s₁, s₂]
  rfl

private def adjacent (i j : Fin 3) : T ⟶ D ⊗ D :=
  CartesianMonoidalCategory.lift (input (-1) ≫ stage.proj i) (input (-1) ≫ stage.proj j)

private theorem adjacentMixed (i j : Fin 3) :
    (adjacent i j ≫ doubledProductCoord R) PUnit.unit =
      ι R (sample (-1) i) * ι R (sample (-1) j) +
        ι R (sample (-1) i) * ι R (sample (-1) j) := by
  unfold adjacent
  simp only [doubledProductCoord, AddMonObj.comp_add, multiply_ι, MonObj.comp_mul,
    lift_fst_assoc, lift_snd_assoc]
  rfl

example : ((adjacent 0 1 ≫ doubledProductCoord R) PUnit.unit).snd.snd = 2 ∧
    ((adjacent 1 2 ≫ doubledProductCoord R) PUnit.unit).snd.snd = -2 := by
  rw [adjacentMixed, adjacentMixed, s₀, s₁, s₂]
  exact ⟨rfl, rfl⟩

private theorem noncancellingMixed : (finiteMixedSum R stage (sample 1)).snd.snd = 4 := by
  rw [evalMixed]
  simp only [Fin.sum_univ_three, s₀, s₁, s₂]
  rfl

example : ¬ ∃ q : T ⟶ finiteAdditionDomain R stage,
    q ≫ finiteAdditionInput R stage = input 1 := by
  rintro ⟨q, hq⟩
  have hzero : input 1 ≫ finiteMixedSum R stage = 0 := by
    rw [← hq, Category.assoc]
    simp only [finiteAdditionInput, pullback.condition, AddMonObj.comp_zero]
  have h := congrArg (fun g : T ⟶ R ↦ (g PUnit.unit).snd.snd) hzero
  change (finiteMixedSum R stage (sample 1)).snd.snd = 0 at h
  exact (by decide : (4 : ℤ) ≠ 0) (noncancellingMixed.symm.trans h)

example (c : Fan (fun _ : Fin 0 ↦ D)) :
    finiteCarrierSum R c = 0 ∧ finiteMixedSum R c = 0 := by
  simp [finiteCarrierSum, finiteMixedSum]

end SquareZeroFiniteAdditionTest
