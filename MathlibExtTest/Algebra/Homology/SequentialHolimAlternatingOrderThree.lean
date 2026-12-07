/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.SequentialHolimDoublingIntegers
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitAdditive

/-!
# The alternating holim class has exact order three

The alternating sequence is not a boundary. Its triple is the actual
boundary of the integer sequence -2,-1,-2,-1,..., so its native cokernel
and holim H¹ classes have exact order three. The multiplication-by-three
strict tower map consequently kills this concrete nonzero class.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open SequentialHolimDyadicArithmetic SequentialHolimDoublingIntegers

namespace SequentialHolimAlternatingOrderThree

/-- An actual periodic integer preimage of three times the alternating sequence. -/
def triplePreimage (n : ℕ) : ℤ := if n % 2 = 0 then -2 else -1

theorem triplePreimage_difference (n : ℕ) :
    triplePreimage n - 2 * triplePreimage (n + 1) = 3 * alternating n := by
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by have := Nat.mod_lt n (by omega : 0 < 2); omega
  rcases hn with hn | hn
  · have hs : (n + 1) % 2 = 1 := by omega
    simp [triplePreimage, alternating, hn, hs]
  · have hs : (n + 1) % 2 = 0 := by omega
    simp [triplePreimage, alternating, hn, hs]

/-- Place the boundary witness in the actual categorical tower product. -/
def triplePreimageProduct : sequentialProduct integerTower := productIso.inv.hom triplePreimage

theorem triplePreimageProduct_coordinate (n : ℕ) :
    coordinate triplePreimageProduct n = triplePreimage n := by
  have h := congrArg (fun f : ModuleCat.of ℤ (ℕ → ℤ) ⟶ ModuleCat.of ℤ (ℕ → ℤ) =>
    (f.hom triplePreimage) n) productIso.inv_hom_id
  simpa only [triplePreimageProduct, productIso, coordinate, ModuleCat.comp_apply] using h

/-- The witness is a boundary for the actual product difference, with its original sign. -/
theorem triplePreimageProduct_boundary :
    (sequentialDifference integerTower).hom triplePreimageProduct = (3 : ℤ) • alternatingProduct := by
  have hi : Function.Injective productIso.hom.hom :=
    (ModuleCat.mono_iff_injective productIso.hom).mp inferInstance
  apply hi
  funext n
  change coordinate ((sequentialDifference integerTower).hom triplePreimageProduct) n =
    coordinate ((3 : ℤ) • alternatingProduct) n
  rw [difference_coordinate, triplePreimageProduct_coordinate, triplePreimageProduct_coordinate,
    coordinate_smul, coordinate_alternatingProduct]
  simpa only [smul_eq_mul]
    using triplePreimage_difference n

/-- Three times the actual native difference-cokernel class is zero. -/
theorem triple_alternatingCokernelClass_zero : (3 : ℤ) • alternatingCokernelClass = 0 := by
  have h := congrArg (fun f => f.hom triplePreimageProduct)
    (cokernel.condition (sequentialDifference integerTower))
  rw [ModuleCat.comp_apply, triplePreimageProduct_boundary, map_smul] at h
  simpa only [alternatingCokernelClass, sequentialLimOneπ, ModuleCat.hom_zero, LinearMap.zero_apply]
    using h

/-- This is an actual torsion cohomology class of cone(D)[-1]. -/
theorem triple_alternatingHolimClass_zero : (3 : ℤ) • alternatingHolimClass = 0 := by
  rw [alternatingHolimClass, ← map_smul, triple_alternatingCokernelClass_zero, map_zero]

/-- Its double remains nonzero, so the vanishing triple is not a zero-class witness. -/
theorem double_alternatingHolimClass_ne_zero : (2 : ℤ) • alternatingHolimClass ≠ 0 := by
  intro h₂
  have h : (3 - 2 : ℤ) • alternatingHolimClass = 0 := by
    rw [sub_smul, triple_alternatingHolimClass_zero, h₂, sub_self]
  exact alternatingHolimClass_ne_zero (by simpa only [show (3 - 2 : ℤ) = 1 by rfl, one_smul] using h)

/-- The actual coefficient endomorphism of the inverse cochain-complex tower. -/
def coefficientThree : cochainTower ⟶ cochainTower := (3 : ℤ) • 𝟙 cochainTower

/-- Its holim map is the actual native cone-and-shift map. -/
def coefficientThreeHolimMap : holim ⟶ holim := sequentialHomotopyLimitMap coefficientThree

theorem coefficientThreeHolimMap_eq : coefficientThreeHolimMap = (3 : ℤ) • 𝟙 holim := by
  rw [coefficientThreeHolimMap, coefficientThree, sequentialHomotopyLimitMap_zsmul,
    sequentialHomotopyLimitMap_id]

/-- The native cohomology functor gives the actual coefficient action on H¹. -/
theorem coefficientThree_homologyMap_eq :
    homologyMap coefficientThreeHolimMap 1 = (3 : ℤ) • 𝟙 (holim.homology 1) := by
  change (homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 1).map
    coefficientThreeHolimMap = _
  rw [coefficientThreeHolimMap_eq, Functor.map_zsmul, Functor.map_id]

/-- An actual strict coefficient tower map kills a concrete nonzero holim cohomology class. -/
theorem coefficientThree_kills_alternatingHolimClass :
    (homologyMap coefficientThreeHolimMap 1).hom alternatingHolimClass = 0 := by
  rw [coefficientThree_homologyMap_eq]
  change (3 : ℤ) • alternatingHolimClass = 0
  exact triple_alternatingHolimClass_zero

example : alternatingHolimClass ≠ 0 ∧ (3 : ℤ) • alternatingHolimClass = 0 :=
  ⟨alternatingHolimClass_ne_zero, triple_alternatingHolimClass_zero⟩

example : (2 : ℤ) • alternatingHolimClass ≠ 0 := double_alternatingHolimClass_ne_zero

example : (homologyMap coefficientThreeHolimMap 1).hom alternatingHolimClass = 0 :=
  coefficientThree_kills_alternatingHolimClass

end SequentialHolimAlternatingOrderThree
