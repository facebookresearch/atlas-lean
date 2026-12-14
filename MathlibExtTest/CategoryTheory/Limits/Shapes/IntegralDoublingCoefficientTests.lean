/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.CategoryTheory.Limits.Shapes.IntegralDoublingRightDerivedLimitTests
public import Mathlib.Algebra.Homology.Additive

/-!
# Coefficient maps on the original order-three derived-limit class

Stagewise integral scalar maps commute with the original doubling tower.
The native product and cokernel projections compute their induced lim-one
maps. The existing natural R¹lim comparison then computes the ACTUAL
right-derived maps, without an assumed additivity law for right derivation.

Stagewise multiplication by three is nonzero but kills the chosen order-three
R¹lim class. Multiplication by two sends that class to its negative, which
is nonzero and differs from the original class. Native scalar endomorphisms
of the actual cofree-complex limit give the same square through its H¹ chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.IntegralDoublingCoefficients

/-- The actual stagewise scalar transformation of the original doubling tower. -/
def scalarTowerMap (a : ℤ) : IntegralDoublingLimOne.tower ⟶ IntegralDoublingLimOne.tower where
  app _ := IntegralDoublingLimOne.integerScalar a
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change a * (IntegralDoublingLimOne.tower.map f).hom z =
      (IntegralDoublingLimOne.tower.map f).hom (a * z)
    simpa only [smul_eq_mul] using
      ((IntegralDoublingLimOne.tower.map f).hom.map_smul a z).symm

@[simp]
theorem scalarTowerMap_app (a : ℤ) (n : ℕ) :
    (scalarTowerMap a).app (op n) = IntegralDoublingLimOne.integerScalar a := rfl

/-- The original bonding map is still multiplication by two at both endpoints. -/
theorem scalarTowerMap_bonding (a : ℤ) (n : ℕ) :
    IntegralDoublingLimOne.integerScalar 2 ≫ (scalarTowerMap a).app (op n) =
      (scalarTowerMap a).app (op (n + 1)) ≫ IntegralDoublingLimOne.integerScalar 2 := by
  simpa only [IntegralDoublingLimOne.tower_transition] using
    (scalarTowerMap a).naturality (homOfLE (Nat.le_succ n)).op

/-- Multiplication by three is a nonzero map at EVERY original stage. -/
theorem scalar_three_stage_ne_zero (n : ℕ) : (scalarTowerMap 3).app (op n) ≠ 0 := by
  intro hz
  have hv := congrArg
    (fun f : IntegralDoublingLimOne.Z ⟶ IntegralDoublingLimOne.Z => f.hom (1 : ℤ)) hz
  have hthree : (3 : ℤ) = 0 := by
    simpa only [scalarTowerMap_app, IntegralDoublingLimOne.integerScalar_apply, mul_one,
      ModuleCat.hom_zero, LinearMap.zero_apply] using hv
  exact (by decide : (3 : ℤ) ≠ 0) hthree

/-- Natural scalar coefficients are the literal integer multiplication maps. -/
theorem integerScalar_nat (n : ℕ) :
    IntegralDoublingLimOne.integerScalar (n : ℤ) = n • (𝟙 IntegralDoublingLimOne.Z) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (n : ℤ) * z = n • z
  simp only [nsmul_eq_mul]

/-- Original product projections determine the actual product map of the coefficient change. -/
theorem scalarProductMap_nat (n : ℕ) :
    sequentialProductMap (scalarTowerMap (n : ℤ)) =
      n • (𝟙 IntegralDoublingLimOne.product) := by
  apply Pi.hom_ext
  intro k
  rw [sequentialProductMap_π, scalarTowerMap_app, integerScalar_nat]
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    Category.comp_id, Category.id_comp]

theorem scalarProductMap_original_tuple (n : ℕ) :
    (sequentialProductMap (scalarTowerMap (n : ℤ))).hom
      IntegralDoublingLimOne.representative = n • IntegralDoublingLimOne.representative := by
  simp only [scalarProductMap_nat, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The ORIGINAL epic cokernel projection determines the actual induced lim-one map. -/
theorem scalarLimOneMap_nat (n : ℕ) :
    sequentialLimOneMap (scalarTowerMap (n : ℤ)) =
      n • (𝟙 (sequentialLimOne IntegralDoublingLimOne.tower)) := by
  apply (cancel_epi (sequentialLimOneπ IntegralDoublingLimOne.tower)).mp
  rw [sequentialLimOneπ_comp_map, scalarProductMap_nat]
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    Category.comp_id, Category.id_comp]

/-- The computed natural comparison gives the ACTUAL right-derived map, not an additivity input. -/
theorem scalarRightDerivedMap_nat (n : ℕ) :
    (IntegralDoublingRightDerivedLimit.inverseLimit.rightDerived 1).map
        (scalarTowerMap (n : ℤ)) =
      n • (𝟙 IntegralDoublingRightDerivedLimit.firstDerivedLimit) := by
  calc
    _ = (sequentialRightDerivedOneIsoLimOne
          IntegralDoublingRightDerivedLimit.IntegralModules IntegralDoublingLimOne.tower).hom ≫
        sequentialLimOneMap (scalarTowerMap (n : ℤ)) ≫
        (sequentialRightDerivedOneIsoLimOne
          IntegralDoublingRightDerivedLimit.IntegralModules IntegralDoublingLimOne.tower).inv :=
      sequentialRightDerivedOne_map_eq
        IntegralDoublingRightDerivedLimit.IntegralModules (scalarTowerMap (n : ℤ))
    _ = _ := by
      simp only [scalarLimOneMap_nat, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
        Category.comp_id, Category.id_comp, Iso.hom_inv_id]

/-- Evaluation retains the chosen ORIGINAL order-three class in native R¹lim. -/
theorem scalarRightDerivedMap_class (n : ℕ) :
    ((IntegralDoublingRightDerivedLimit.inverseLimit.rightDerived 1).map
        (scalarTowerMap (n : ℤ))).hom IntegralDoublingRightDerivedLimit.originalDerivedClass =
      n • IntegralDoublingRightDerivedLimit.originalDerivedClass := by
  simp only [scalarRightDerivedMap_nat, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- Multiplication by three kills the chosen class under the actual native right-derived map.
-/
theorem scalar_three_class_zero :
    ((IntegralDoublingRightDerivedLimit.inverseLimit.rightDerived 1).map
      (scalarTowerMap 3)).hom IntegralDoublingRightDerivedLimit.originalDerivedClass = 0 := by
  rw [scalarRightDerivedMap_class, IntegralDoublingRightDerivedLimit.originalDerivedClass_three]

/-- The annihilator three identifies the actual coefficient-two image with the negative class. -/
theorem scalar_two_class_neg :
    ((IntegralDoublingRightDerivedLimit.inverseLimit.rightDerived 1).map
        (scalarTowerMap 2)).hom IntegralDoublingRightDerivedLimit.originalDerivedClass =
      -IntegralDoublingRightDerivedLimit.originalDerivedClass := by
  rw [scalarRightDerivedMap_class]
  calc
    (2 : ℕ) • IntegralDoublingRightDerivedLimit.originalDerivedClass =
        (3 : ℕ) • IntegralDoublingRightDerivedLimit.originalDerivedClass -
          IntegralDoublingRightDerivedLimit.originalDerivedClass := by
      rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul, add_sub_cancel_right]
    _ = _ := by rw [IntegralDoublingRightDerivedLimit.originalDerivedClass_three, zero_sub]

theorem scalar_two_class_ne_zero :
    ((IntegralDoublingRightDerivedLimit.inverseLimit.rightDerived 1).map
      (scalarTowerMap 2)).hom IntegralDoublingRightDerivedLimit.originalDerivedClass ≠ 0 := by
  rw [scalar_two_class_neg]
  exact neg_ne_zero.mpr IntegralDoublingRightDerivedLimit.originalDerivedClass_ne_zero

/-- Coefficient two changes the original class; its order-three image is not the original one. -/
theorem scalar_two_class_ne_self :
    ((IntegralDoublingRightDerivedLimit.inverseLimit.rightDerived 1).map
        (scalarTowerMap 2)).hom IntegralDoublingRightDerivedLimit.originalDerivedClass ≠
      IntegralDoublingRightDerivedLimit.originalDerivedClass := by
  intro hz
  have htwo : (2 : ℕ) • IntegralDoublingRightDerivedLimit.originalDerivedClass =
      IntegralDoublingRightDerivedLimit.originalDerivedClass :=
    (scalarRightDerivedMap_class 2).symm.trans hz
  have hthree : (3 : ℕ) • IntegralDoublingRightDerivedLimit.originalDerivedClass =
      IntegralDoublingRightDerivedLimit.originalDerivedClass := by
    calc
      _ = (2 : ℕ) • IntegralDoublingRightDerivedLimit.originalDerivedClass +
          IntegralDoublingRightDerivedLimit.originalDerivedClass := by
        rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul]
      _ = IntegralDoublingRightDerivedLimit.originalDerivedClass +
          IntegralDoublingRightDerivedLimit.originalDerivedClass := by rw [htwo]
      _ = (2 : ℕ) • IntegralDoublingRightDerivedLimit.originalDerivedClass :=
        (two_nsmul IntegralDoublingRightDerivedLimit.originalDerivedClass).symm
      _ = IntegralDoublingRightDerivedLimit.originalDerivedClass := htwo
  exact IntegralDoublingRightDerivedLimit.originalDerivedClass_ne_zero
    (hthree.symm.trans IntegralDoublingRightDerivedLimit.originalDerivedClass_three)

/-- The native scalar cochain endomorphism of the actual cofree tower limit. -/
def cofreeScalar (n : ℕ) :
    IntegralDoublingCofreeHomology.cofreeLimit ⟶ IntegralDoublingCofreeHomology.cofreeLimit :=
  n • (𝟙 IntegralDoublingCofreeHomology.cofreeLimit)

/-- Native homology additivity and the computed R¹map give the actual original-chart square. -/
theorem cofreeScalar_derived_square (n : ℕ) :
    IntegralDoublingCofreeHomology.firstHomologyFunctor.map (cofreeScalar n) ≫
        IntegralDoublingRightDerivedLimit.originalHomologyToDerivedIso.hom =
      IntegralDoublingRightDerivedLimit.originalHomologyToDerivedIso.hom ≫
        (IntegralDoublingRightDerivedLimit.inverseLimit.rightDerived 1).map
          (scalarTowerMap (n : ℤ)) := by
  simp only [cofreeScalar, Functor.map_nsmul, Functor.map_id, scalarRightDerivedMap_nat,
    Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

/-- Evaluating the same square preserves the ORIGINAL cofree-limit order-three class. -/
theorem cofreeScalar_derived_class (n : ℕ) :
    IntegralDoublingRightDerivedLimit.originalHomologyToDerivedIso.hom.hom
        ((IntegralDoublingCofreeHomology.firstHomologyFunctor.map (cofreeScalar n)).hom
          IntegralDoublingCofreeHomology.originalHomologyClass) =
      ((IntegralDoublingRightDerivedLimit.inverseLimit.rightDerived 1).map
        (scalarTowerMap (n : ℤ))).hom IntegralDoublingRightDerivedLimit.originalDerivedClass := by
  have h := congrArg
    (fun f : IntegralDoublingCofreeHomology.firstHomology ⟶
        IntegralDoublingRightDerivedLimit.firstDerivedLimit =>
      f.hom IntegralDoublingCofreeHomology.originalHomologyClass) (cofreeScalar_derived_square n)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    IntegralDoublingRightDerivedLimit.originalHomologyToDerivedIso_class] using h

end MathlibExtTest.IntegralDoublingCoefficients
