/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import all MathlibExt.RingTheory.AugmentedWeilAlgebra.Basic
import all MathlibExt.RingTheory.AugmentedWeilAlgebra.SquareZero
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-! In a pullback over a positive-rank target, the first projection has a whole section.
It forgets the second tangent coordinate on the other leg. -/

open CategoryTheory AugmentedWeilAlgebra

namespace AugmentedPullbackSplitProjectionTests

private abbrev A := finiteSquareZero.{0} ℚ 1
private abbrev B := finiteSquareZero.{0} ℚ 2
private abbrev F := forgetToCommAlgCat.{0, 0} (𝕜 := ℚ)

private def scale : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) where
  toFun v _ := -2 * v 0
  map_add' v w := funext fun _ ↦ mul_add (-2) (v 0) (w 0)
  map_smul' a v := funext fun _ ↦ mul_left_comm (-2) a (v 0)

private def retainFirst : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) where
  toFun v _ := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def signedPair : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![-2 * v 0, 3 * v 0]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' a v := by ext i; fin_cases i <;> simp [mul_left_comm]

private abbrev f : A ⟶ A := finiteSquareZeroMap ℚ scale
private abbrev g : B ⟶ A := finiteSquareZeroMap ℚ retainFirst
private abbrev P := pullbackWeil f g
private abbrev fst : P ⟶ A := pullbackFst f g
private abbrev snd : P ⟶ B := pullbackSnd f g

private theorem compatible : (𝟙 A) ≫ f = finiteSquareZeroMap ℚ signedPair ≫ g := by
  have h : retainFirst.comp signedPair = scale := by ext v i; rfl
  rw [Category.id_comp, ← finiteSquareZeroMap_comp, h]

private def suppliedSection : A ⟶ P :=
  pullbackLift f g (𝟙 A) (finiteSquareZeroMap ℚ signedPair) compatible

private def oneEntry (s t : ℚ) : A.carrier := ULift.up ⟨s, fun _ ↦ t⟩
private def twoEntry (s t u : ℚ) : B.carrier := ULift.up ⟨s, ![t, u]⟩

private def readLeft (a : A.carrier) : ℚ × ℚ :=
  let p := (F.map (suppliedSection ≫ fst)).hom a
  (p.down.fst, p.down.snd 0)

private def readRight (a : A.carrier) : ℚ × ℚ × ℚ :=
  let p := (F.map (suppliedSection ≫ snd)).hom a
  (p.down.fst, p.down.snd 0, p.down.snd 1)

example : readLeft (oneEntry 7 (-5)) = (7, -5) := rfl
example : readLeft (oneEntry (-4) 2) = (-4, 2) := rfl

private theorem readRight_entry (s t : ℚ) : readRight (oneEntry s t) = (s, -2 * t, 3 * t) := by
  change (((F.map (finiteSquareZeroMap ℚ signedPair)).hom (oneEntry s t)).down.fst,
    ((F.map (finiteSquareZeroMap ℚ signedPair)).hom (oneEntry s t)).down.snd 0,
    ((F.map (finiteSquareZeroMap ℚ signedPair)).hom (oneEntry s t)).down.snd 1) = _
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map]
  rfl

example : readRight (oneEntry 7 (-5)) = (7, 10, -15) := by
  rw [readRight_entry]
  norm_num

example : readRight (oneEntry (-4) 2) = (-4, -4, 6) := by
  rw [readRight_entry]
  norm_num

-- The whole section law is separate from the coordinate calculations.
example : Function.RightInverse (F.map suppliedSection).hom (F.map fst).hom := by
  intro a
  exact DFunLike.congr_fun (congrArg (fun h : A ⟶ A ↦ (F.map h).hom)
    (pullbackLift_fst f g (𝟙 A) (finiteSquareZeroMap ℚ signedPair) compatible)) a

private def hidden : P.carrier := ⟨(oneEntry 0 0, twoEntry 0 0 11), by
  change (F.map f).hom (oneEntry 0 0) = (F.map g).hom (twoEntry 0 0 11)
  apply ULift.ext
  rw [finiteSquareZeroMap_apply, finiteSquareZeroMap_apply]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_map]
    rfl
  · rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_map]
    funext i
    change (-2 : ℚ) * 0 = 0
    exact mul_zero _⟩

example : ((F.map snd).hom hidden).down.snd 1 = 11 := rfl
example : ((F.map snd).hom (0 : P.carrier)).down.snd 1 = 0 := rfl

example : hidden ≠ 0 := by
  intro h
  have h' : (11 : ℚ) = 0 :=
    congrArg (fun p : P.carrier ↦ ((F.map snd).hom p).down.snd 1) h
  norm_num at h'

example : (F.map fst).hom hidden = (F.map fst).hom (0 : P.carrier) := rfl

end AugmentedPullbackSplitProjectionTests
