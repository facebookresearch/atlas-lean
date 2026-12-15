/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionSelfMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.NormNum

/-!
# Noncommutative order in actual native self-resolution maps

The left regular module over the integral matrix ring has the native self
resolution. Right multiplication by the two off-diagonal matrix units
gives original augmented chain maps. Their forward composite reads the
first diagonal unit and their reverse composite the second. Native
degree-zero Ext, chain-map action and homotopy-category maps retain this
order. Positive Ext of the regular source is zero by native projectivity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution

namespace MathlibExtTest.MatrixResolutionComposition

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev regular : ModuleCat.{0} M2 := ModuleCat.of M2 M2

local instance : HasExt.{0} (ModuleCat.{0} M2) :=
  CategoryTheory.hasExt_of_enoughProjectives _

/-- The native self resolution of the original left regular matrix module. -/
abbrev resolution : ProjectiveResolution regular := ProjectiveResolution.self regular

/-- Right multiplication is left-linear over the actual noncommutative matrix ring. -/
def rightMul (a : M2) : regular ⟶ regular :=
  ModuleCat.ofHom (LinearMap.mulRight M2 a)

@[simp] theorem rightMul_apply (a x : M2) : rightMul a x = x * a := rfl

/-- Composition of the actual left-linear maps retains forward matrix multiplication. -/
theorem rightMul_comp (a b : M2) : rightMul a ≫ rightMul b = rightMul (a * b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * a) * b = x * (a * b)
  exact mul_assoc x a b

@[simp] theorem rightMul_one : rightMul 1 = 𝟙 regular := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x * (1 : M2) = x
  exact mul_one x

theorem rightMul_injective : Function.Injective rightMul := by
  intro a b h
  have hh := ConcreteCategory.congr_hom h (1 : M2)
  change (1 : M2) * a = 1 * b at hh
  simpa only [one_mul] using hh

def e11 : M2 := Matrix.single 0 0 1
def e12 : M2 := Matrix.single 0 1 1
def e21 : M2 := Matrix.single 1 0 1
def e22 : M2 := Matrix.single 1 1 1

theorem e12_mul_e21 : e12 * e21 = e11 := by
  simp only [e12, e21, e11, Matrix.single_mul_single_same, one_mul]

theorem e21_mul_e12 : e21 * e12 = e22 := by
  simp only [e21, e12, e22, Matrix.single_mul_single_same, one_mul]

theorem e11_ne_e22 : e11 ≠ e22 := by
  intro h
  have hh := congrArg (fun a : M2 => a 0 0) h
  norm_num [e11, e22, Matrix.single_apply] at hh

theorem e12_ne_zero : e12 ≠ 0 := by
  intro h
  have hh := congrArg (fun a : M2 => a 0 1) h
  norm_num [e12, Matrix.single_apply] at hh

theorem e12_mul_e12 : e12 * e12 = 0 := by
  simp [e12, Matrix.single_mul_single_of_ne]

/-- The original augmented map is the native singleton map of actual right multiplication. -/
abbrev augmentedMap (a : M2) :
    ProjectiveResolution.Hom resolution resolution (rightMul a) := selfHom (rightMul a)

abbrev chainMap (a : M2) : resolution.complex ⟶ resolution.complex :=
  (augmentedMap a).hom

@[simp] theorem chainMap_zero_degree (a : M2) : (chainMap a).f 0 = rightMul a :=
  selfHom_f_zero (rightMul a)

/-- The original augmented chain maps retain forward multiplication before taking any quotient. -/
theorem chainMap_comp (a b : M2) : chainMap a ≫ chainMap b = chainMap (a * b) := by
  change (selfHom (rightMul a)).hom ≫ (selfHom (rightMul b)).hom =
    (selfHom (rightMul (a * b))).hom
  rw [← selfHom_comp_hom, rightMul_comp]

theorem chainMap_base (a : M2) :
    chainBaseMap resolution resolution (chainMap a) = rightMul a :=
  chainBaseMap_selfHom (rightMul a)

theorem forward_chainMap : chainMap e12 ≫ chainMap e21 = chainMap e11 := by
  rw [chainMap_comp, e12_mul_e21]

theorem reverse_chainMap : chainMap e21 ≫ chainMap e12 = chainMap e22 := by
  rw [chainMap_comp, e21_mul_e12]

/-- Actual augmented composition distinguishes the two integral diagonal idempotents. -/
theorem chainMap_order_ne : chainMap e12 ≫ chainMap e21 ≠ chainMap e21 ≫ chainMap e12 := by
  rw [forward_chainMap, reverse_chainMap]
  intro h
  apply e11_ne_e22
  apply rightMul_injective
  simpa only [chainMap_zero_degree] using congrArg (fun u => u.f 0) h

/-- The native degree-zero Ext class of the actual original left-linear map. -/
def degreeZeroClass (a : M2) : Ext.{0} regular regular 0 := Ext.mk₀ (rightMul a)

theorem degreeZeroClass_injective : Function.Injective degreeZeroClass := by
  intro a b h
  exact rightMul_injective ((Ext.mk₀_bijective regular regular).1 h)

theorem degreeZeroClass_product (a b : M2) :
    (degreeZeroClass a).comp (degreeZeroClass b) rfl = degreeZeroClass (a * b) := by
  change (Ext.mk₀ (rightMul a)).comp (Ext.mk₀ (rightMul b)) rfl =
    Ext.mk₀ (rightMul (a * b))
  rw [Ext.mk₀_comp_mk₀, rightMul_comp]

theorem forward_degreeZeroClass :
    (degreeZeroClass e12).comp (degreeZeroClass e21) rfl = degreeZeroClass e11 := by
  rw [degreeZeroClass_product, e12_mul_e21]

theorem reverse_degreeZeroClass :
    (degreeZeroClass e21).comp (degreeZeroClass e12) rfl = degreeZeroClass e22 := by
  rw [degreeZeroClass_product, e21_mul_e12]

/-- The original noncommutative order survives the native degree-zero Yoneda product. -/
theorem degreeZeroClass_order_ne : (degreeZeroClass e12).comp (degreeZeroClass e21) rfl ≠
    (degreeZeroClass e21).comp (degreeZeroClass e12) rfl := by
  rw [forward_degreeZeroClass, reverse_degreeZeroClass]
  exact fun h => e11_ne_e22 (degreeZeroClass_injective h)

theorem degreeZeroClass_e11_ne_zero : degreeZeroClass e11 ≠ 0 := by
  rw [degreeZeroClass, Ext.mk₀_eq_zero_iff]
  intro h
  have hh := ConcreteCategory.congr_hom h (1 : M2)
  have h00 := congrArg (fun a : M2 => a 0 0) hh
  norm_num [rightMul_apply, e11, Matrix.single_apply] at h00

/-- The actual native chain action reads the original matrix product in degree zero. -/
theorem chain_action_degreeZeroClass (a b : M2) :
    chainExtAction resolution resolution (chainMap a) regular 0 (degreeZeroClass b) =
      degreeZeroClass (a * b) := by
  change chainExtAction resolution resolution (selfHom (rightMul a)).hom regular 0
    (Ext.mk₀ (rightMul b)) = Ext.mk₀ (rightMul (a * b))
  rw [chainExtAction_selfHom_mk₀, rightMul_comp]

theorem forward_chain_action :
    chainExtAction resolution resolution (chainMap e12 ≫ chainMap e21) regular 0
      (degreeZeroClass 1) =
      degreeZeroClass e11 := by
  rw [forward_chainMap, chain_action_degreeZeroClass, mul_one]

theorem reverse_chain_action :
    chainExtAction resolution resolution (chainMap e21 ≫ chainMap e12) regular 0
      (degreeZeroClass 1) =
      degreeZeroClass e22 := by
  rw [reverse_chainMap, chain_action_degreeZeroClass, mul_one]

/-- Contravariant composition acts by the same forward product of original chain maps. -/
theorem iterated_chain_action :
    chainExtAction resolution resolution (chainMap e12) regular 0
      (chainExtAction resolution resolution (chainMap e21) regular 0 (degreeZeroClass 1)) =
        degreeZeroClass e11 := by
  rw [chain_action_degreeZeroClass, mul_one, chain_action_degreeZeroClass, e12_mul_e21]

/-- The coefficient square uses the actual original chain action and native Yoneda composition. -/
theorem coefficient_square (a b c : M2) :
    chainExtAction resolution resolution (chainMap a) regular 0
      ((degreeZeroClass b).comp (degreeZeroClass c) rfl) =
        (chainExtAction resolution resolution (chainMap a) regular 0 (degreeZeroClass b)).comp
          (degreeZeroClass c) rfl :=
  chainExtAction_coefficient resolution resolution (chainMap a) 0 (degreeZeroClass b) (rightMul c)

/-- A genuine native lift has the same action as the original singleton chain map. -/
theorem native_lift_action (a b : M2) :
    chainExtAction resolution resolution (lift (rightMul a) resolution resolution) regular 0
      (degreeZeroClass b) = degreeZeroClass (a * b) := by
  rw [chainExtAction_homotopy resolution resolution (selfHom_liftHomotopy (rightMul a)),
    chain_action_degreeZeroClass]

/-- A homotopy between the two differently ordered composites would identify their base maps. -/
theorem no_order_homotopy :
    ¬ Nonempty (Homotopy (chainMap e12 ≫ chainMap e21) (chainMap e21 ≫ chainMap e12)) := by
  rintro ⟨H⟩
  have h := chainBaseMap_eq_of_homotopy resolution resolution H
  rw [forward_chainMap, reverse_chainMap, chainMap_base, chainMap_base] at h
  exact e11_ne_e22 (rightMul_injective h)

/-- The original quotient-category maps also distinguish forward from reverse composition. -/
theorem quotient_order_ne :
    (HomotopyCategory.quotient (ModuleCat M2) _).map (chainMap e12 ≫ chainMap e21) ≠
      (HomotopyCategory.quotient (ModuleCat M2) _).map (chainMap e21 ≫ chainMap e12) := by
  intro h
  exact no_order_homotopy ⟨HomotopyCategory.homotopyOfEq _ _ h⟩

/-- The matrix-ring source is genuinely projective, so positive Ext is zero. -/
theorem positive_ext_zero (M : ModuleCat.{0} M2) (n : ℕ)
    (α : Ext.{0} regular M (n + 1)) : α = 0 := Ext.eq_zero_of_projective α

example : rightMul e12 ≫ rightMul e21 = rightMul e11 := by
  rw [rightMul_comp, e12_mul_e21]

example : rightMul e21 ≫ rightMul e12 = rightMul e22 := by
  rw [rightMul_comp, e21_mul_e12]

example : (chainMap e12).f 0 (1 : M2) = e12 := by
  rw [chainMap_zero_degree, rightMul_apply, one_mul]

example : (degreeZeroClass e12).comp (degreeZeroClass e21) rfl = degreeZeroClass e11 :=
  forward_degreeZeroClass

example : (degreeZeroClass e21).comp (degreeZeroClass e12) rfl = degreeZeroClass e22 :=
  reverse_degreeZeroClass

example : degreeZeroClass e11 ≠ degreeZeroClass e22 :=
  fun h => e11_ne_e22 (degreeZeroClass_injective h)

example (M : ModuleCat.{0} M2) (α : Ext.{0} regular M 1) : α = 0 :=
  positive_ext_zero M 0 α

end MathlibExtTest.MatrixResolutionComposition
