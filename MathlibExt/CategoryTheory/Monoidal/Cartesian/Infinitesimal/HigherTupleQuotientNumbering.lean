/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelectorCoequalizer

/-!
# Changing the numbering of the label coequalizer

The canonical comparison of two numbered limit forks is coordinate selection
along the change of numbering. Selection is contravariant in the labels.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "HasTuple[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {n m p q : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasTuple[R,k,n]]
  [HasProduct (fun _ : Fin m ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)]
  [HasTuple[R,k,m]]
  [HasProduct (fun _ : Fin p ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin p ↦ R)]
  [HasTuple[R,k,p]]
  [HasProduct (fun _ : Fin q ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin q ↦ R)]
  [HasTuple[R,k,q]]
  (u v : Fin m → Fin n)
  (first : Function.Coequalizer u v ≃ Fin p) (second : Function.Coequalizer u v ≃ Fin q)

local notation "fork[" e "]" => selectorCoequalizerFork R k u v e
local notation "lim[" e "]" => selectorCoequalizerForkIsLimit R k u v e
local notation "comparison" => IsLimit.conePointUniqueUpToIso lim[first] lim[second]

/-- The forward comparison at a new coordinate reads the old coordinate of the same class. -/
theorem selectorCoequalizerNumbering_hom :
    (comparison).hom = select R k (second.symm.trans first : Fin q → Fin p) := by
  let x : Fin n → Fin p := fun i ↦ first (Function.Coequalizer.mk u v i)
  let y : Fin n → Fin q := fun i ↦ second (Function.Coequalizer.mk u v i)
  let t : Fin q → Fin p := second.symm.trans first
  have e : x = t ∘ y := by
    funext i
    exact (congrArg first (second.symm_apply_apply (Function.Coequalizer.mk u v i))).symm
  have a : (comparison).hom ≫ fork[second].ι = select R k x :=
    IsLimit.conePointUniqueUpToIso_hom_comp lim[first] lim[second] WalkingParallelPair.zero
  have b : select R k t ≫ fork[second].ι = select R k x :=
    (select_comp R k t y).trans (congrArg (fun f : Fin n → Fin p ↦ select R k f) e.symm)
  exact Fork.IsLimit.hom_ext lim[second] (a.trans b.symm)

/-- The inverse reads coordinates along the reversed change of numbering. -/
theorem selectorCoequalizerNumbering_inv :
    (comparison).inv = select R k (first.symm.trans second : Fin p → Fin q) := by
  let x : Fin n → Fin q := fun i ↦ second (Function.Coequalizer.mk u v i)
  let y : Fin n → Fin p := fun i ↦ first (Function.Coequalizer.mk u v i)
  let t : Fin p → Fin q := first.symm.trans second
  have e : x = t ∘ y := by
    funext i
    exact (congrArg second (first.symm_apply_apply (Function.Coequalizer.mk u v i))).symm
  have a : (comparison).inv ≫ fork[first].ι = select R k x :=
    IsLimit.conePointUniqueUpToIso_inv_comp lim[first] lim[second] WalkingParallelPair.zero
  have b : select R k t ≫ fork[first].ι = select R k x :=
    (select_comp R k t y).trans (congrArg (fun f : Fin n → Fin q ↦ select R k f) e.symm)
  exact Fork.IsLimit.hom_ext lim[first] (a.trans b.symm)

end CategoryTheory.higherInfinitesimalsTuple
