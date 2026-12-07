/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroFrobenius
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! The two Boolean stages yield distinct sum and product readbacks for Frobenius. The
nonzero nilpotent gives an element of an independently constructed limiting carrier fibre. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj CommRingObj

namespace SquareZeroFrobeniusTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev K := ZMod 2
private abbrev R := DualNumber K
private abbrev D := firstOrderInfinitesimals R

private theorem two_zero : (2 : 𝟙_ Type ⟶ R) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  change (2 : R) = 0
  rw [← map_ofNat (algebraMap K R) 2, show (2 : K) = 0 by decide, map_zero]

private theorem twice (x : R) : x + x = 0 := by
  have ht : (2 : R) = 0 := congrArg (fun f : 𝟙_ Type ⟶ R ↦ f PUnit.unit) two_zero
  rw [← two_mul, ht, zero_mul]

private abbrev eps : R := TrivSqZeroExt.inr (1 : K)
private abbrev u : R := 1 + eps
private theorem eps_sq : eps * eps = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
private theorem eps_ne : eps ≠ 0 := fun h ↦
  (one_ne_zero : (1 : K) ≠ 0) (congrArg TrivSqZeroExt.snd h)
private theorem u_sq : u * u = 1 := by
  show (1 + eps) * (1 + eps) = 1
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, eps_sq, add_zero,
    add_assoc, twice, add_zero]

private abbrev fr : R ⟶ R := (frobenius R two_zero).hom
private def x : Bool ⟶ R := ↾fun _ ↦ u
private def y : Bool ⟶ R := ↾fun t ↦ if t then eps else u

example : fr eps = 0 ∧ eps ≠ 0 := ⟨eps_sq, eps_ne⟩
example : fr u = 1 ∧ fr u ≠ 0 := ⟨u_sq, u_sq.trans_ne one_ne_zero⟩

-- Evaluate Frobenius after and before addition, without its additive morphism law.
example : ((x + y) ≫ fr) true = 1 ∧ ((x + y) ≫ fr) false = 0 := by
  change (u + eps) * (u + eps) = 1 ∧ (u + u) * (u + u) = 0
  have h : u + eps = 1 := by rw [show u = 1 + eps from rfl, add_assoc, twice, add_zero]
  rw [h, twice, one_mul, zero_mul]
  exact ⟨rfl, rfl⟩

example : ((x ≫ fr) + (y ≫ fr)) true = 1 ∧ ((x ≫ fr) + (y ≫ fr)) false = 0 := by
  change u * u + eps * eps = 1 ∧ u * u + u * u = 0
  rw [u_sq, eps_sq, add_zero, twice]
  exact ⟨rfl, rfl⟩

-- Evaluate Frobenius after and before multiplication at both stages independently.
example : ((x * y) ≫ fr) true = 0 ∧ ((x * y) ≫ fr) false = 1 := by
  change (u * eps) * (u * eps) = 0 ∧ (u * u) * (u * u) = 1
  have h : u * eps = eps := by rw [show u = 1 + eps from rfl, add_mul, one_mul, eps_sq, add_zero]
  rw [h, eps_sq, u_sq, one_mul]
  exact ⟨rfl, rfl⟩

example : ((x ≫ fr) * (y ≫ fr)) true = 0 ∧ ((x ≫ fr) * (y ≫ fr)) false = 1 := by
  change (u * u) * (eps * eps) = 0 ∧ (u * u) * (u * u) = 1
  rw [u_sq, eps_sq, mul_zero, one_mul]
  exact ⟨rfl, rfl⟩

private abbrev Fibre := {r : R // r * r = 0}
private def leg : Fibre ⟶ R := ↾Subtype.val
private def carrierFork : Fork fr (0 : R ⟶ R) :=
  Fork.ofι leg (ConcreteCategory.hom_ext _ _ fun x : Fibre ↦ x.property)

private def carrierLimit : IsLimit carrierFork := by
  apply Fork.IsLimit.mk'
  intro s
  refine ⟨↾fun x ↦ ⟨s.ι x, ?_⟩, ?_, ?_⟩
  · exact congrArg (fun f : s.pt ⟶ R ↦ f x) s.condition
  · rfl
  · intro m hm
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : s.pt ⟶ R ↦ f x) hm

private abbrev comparison : Fibre ≅ D := frobeniusZeroFibreIso R two_zero carrierLimit
private def nilpotent : Fibre := ⟨eps, eps_sq⟩
private def diskNilpotent : 𝟙_ Type ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ eps)
    (ConcreteCategory.hom_ext _ _ fun _ ↦ eps_sq)

-- Read the forward comparison by the native equalizer projection, not its readback theorem.
example : ι R (comparison.hom nilpotent) = eps := by
  have h : comparison.hom ≫ ι R = leg :=
    (limit.isLimit _).fac carrierFork WalkingParallelPair.zero
  exact congrArg (fun f : Fibre ⟶ R ↦ f nilpotent) h

-- Read the inverse on a separately lifted disk point using the supplied limiting fork.
example : (comparison.inv (diskNilpotent PUnit.unit)).val = eps := by
  have h : comparison.inv ≫ leg = ι R :=
    carrierLimit.fac (limit.cone _) WalkingParallelPair.zero
  have h' : diskNilpotent ≫ ι R = (↾fun _ ↦ eps) := by
    unfold diskNilpotent
    apply lift_ι
  exact (congrArg (fun f : D ⟶ R ↦ f (diskNilpotent PUnit.unit)) h).trans
    (congrArg (fun f : 𝟙_ Type ⟶ R ↦ f PUnit.unit) h')

private def nilpotentLine : AddGrp.mk K ⟶ AddGrp.mk R :=
  AddGrp.homMk'' (↾TrivSqZeroExt.inr)
    (by
      apply ConcreteCategory.hom_ext
      intro t
      change (TrivSqZeroExt.inr (0 : K) : R) = 0
      exact TrivSqZeroExt.inr_zero K)
    (by
      apply ConcreteCategory.hom_ext
      intro t
      change (TrivSqZeroExt.inr (t.1 + t.2) : R) =
        TrivSqZeroExt.inr t.1 + TrivSqZeroExt.inr t.2
      exact TrivSqZeroExt.inr_add K t.1 t.2)

private def lineFork : KernelFork (additiveFrobenius R two_zero) :=
  KernelFork.ofι nilpotentLine (by
    apply AddGrp.hom_ext
    apply ConcreteCategory.hom_ext
    intro t
    change (TrivSqZeroExt.inr t : R) * TrivSqZeroExt.inr t = 0
    exact TrivSqZeroExt.inr_mul_inr _ _ _)

-- Read the actual additive kernel lift on the nilpotent line through its native fork leg.
example :
    let m := (additiveFrobeniusKernelIsLimit R two_zero).lift lineFork
    ι R (m.hom.hom (1 : K)) = eps := by
  dsimp only
  have h := (additiveFrobeniusKernelIsLimit R two_zero).fac lineFork WalkingParallelPair.zero
  exact congrArg (fun f : AddGrp.mk K ⟶ AddGrp.mk R ↦ f.hom.hom (1 : K)) h

-- Unfold the kernel lift on the line to the original disk lift and evaluate its coordinate.
example :
    let m := (additiveFrobeniusKernelIsLimit R two_zero).lift lineFork
    ι R (m.hom.hom (1 : K)) = eps := by
  let d : K ⟶ R := ↾TrivSqZeroExt.inr
  have hd : d * d = 0 := ConcreteCategory.hom_ext _ _ fun t ↦
    TrivSqZeroExt.inr_mul_inr K t t
  change ((firstOrderInfinitesimals.lift d hd ≫ ι R) (1 : K)) = eps
  exact congrArg (fun f : K ⟶ R ↦ f (1 : K)) (lift_ι d hd)

end SquareZeroFrobeniusTest
