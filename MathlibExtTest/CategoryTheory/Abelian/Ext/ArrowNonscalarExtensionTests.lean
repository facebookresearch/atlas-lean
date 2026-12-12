/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.ArrowExtensions
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# A nonscalar arrow extension

The actual arrow `x ↦ (x,2x)` is a nonsplit extension of its two vertex
diagrams. The coefficient map `(x,y) ↦ (x+y,y)` changes its native Ext¹
class to the independently defined arrow `x ↦ (3x,2x)`. The comparison
recovers the two raw values `(1,2)` and `(3,2)`. Both exact vertex
evaluations kill this nonzero class, so the restriction maps detect
strictly less information than the arrow-diagram Ext group.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComposableArrows Abelian
open CategoryTheory.ArrowVertex

namespace ArrowNonscalarExtensionTests

abbrev Base := ModuleCat.{0} ℚ
abbrev A : Base := ModuleCat.of ℚ ℚ
abbrev B : Base := ModuleCat.of ℚ (ℚ × ℚ)

-- The native standard localization supplies the diagram Ext world.
-- The base Ext world is the native small ModuleCat instance.
local instance : HasExt.{1} (Diagrams Base) := HasExt.standard _

def rawUnit : A := 1

def arrow : A ⟶ B := ModuleCat.ofHom
  { toFun := fun x => (x, 2 * x)
    map_add' := by intro x y; ext <;> simp [mul_add]
    map_smul' := by
      intro a x
      ext <;> simp [smul_eq_mul, mul_assoc, mul_left_comm] }

def coefficient : B ⟶ B := ModuleCat.ofHom
  { toFun := fun p => (p.1 + p.2, p.2)
    map_add' := by
      intro p q
      ext <;> simp [add_assoc, add_left_comm, add_comm]
    map_smul' := by intro a p; ext <;> simp [smul_add] }

def changedArrow : A ⟶ B := ModuleCat.ofHom
  { toFun := fun x => (3 * x, 2 * x)
    map_add' := by intro x y; ext <;> simp [mul_add]
    map_smul' := by
      intro a x
      ext <;> simp [smul_eq_mul, mul_assoc, mul_left_comm] }

theorem arrow_rawUnit : arrow rawUnit = (1, 2) := by
  norm_num [arrow, rawUnit]

theorem changedArrow_rawUnit : changedArrow rawUnit = (3, 2) := by
  norm_num [changedArrow, rawUnit]

theorem coefficient_rawValue : coefficient (1, 2) = (3, 2) := by
  norm_num [coefficient]

theorem actual_square : arrow ≫ coefficient = (𝟙 A) ≫ changedArrow := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x + 2 * x, 2 * x) = (3 * x, 2 * x)
  ext <;> ring

theorem arrow_ne_zero : arrow ≠ 0 := by
  intro h
  have h₁ := congrArg (fun k : A ⟶ B => (k rawUnit).1) h
  norm_num [arrow, rawUnit] at h₁

theorem changedArrow_ne_zero : changedArrow ≠ 0 := by
  intro h
  have h₁ := congrArg (fun k : A ⟶ B => (k rawUnit).1) h
  norm_num [changedArrow, rawUnit] at h₁

theorem literal_extension_has_no_section :
    ¬ ∃ s : (source Base).obj A ⟶ ComposableArrows.mk₁ arrow,
      s ≫ extensionProjection arrow = 𝟙 _ := by
  rintro ⟨s, hs⟩
  exact arrow_ne_zero (eq_zero_of_extensionSection arrow s hs)

def originalClass :
    Ext.{1} ((source Base).obj A) ((target Base).obj B) 1 :=
  extensionClass arrow

def mappedClass :
    Ext.{1} ((source Base).obj A) ((target Base).obj B) 1 :=
  originalClass.comp (Ext.mk₀ ((target Base).map coefficient)) (add_zero 1)

def decode (z : Ext.{1} ((source Base).obj A) ((target Base).obj B) 1) :
    A ⟶ B := Ext.addEquiv₀ (degreeShiftEquiv A B 0 z)

theorem decode_extensionClass (f : A ⟶ B) : decode (extensionClass f) = f := by
  change Ext.addEquiv₀ (degreeShiftEquiv A B 0 (extensionClass f)) = f
  rw [degreeShiftEquiv_extensionClass]
  exact Ext.addEquiv₀.apply_symm_apply f

theorem mappedClass_eq_actual_changed_extension : mappedClass = extensionClass changedArrow := by
  change (extensionClass arrow).comp (Ext.mk₀ ((target Base).map coefficient))
      (add_zero 1) = extensionClass changedArrow
  simpa only [Functor.map_id, Ext.mk₀_id_comp] using
    extensionClass_naturality arrow changedArrow (𝟙 A) coefficient actual_square

theorem decode_original_rawUnit : decode originalClass rawUnit = (1, 2) := by
  rw [originalClass, decode_extensionClass]
  exact arrow_rawUnit

theorem decode_mapped_rawUnit : decode mappedClass rawUnit = (3, 2) := by
  rw [mappedClass_eq_actual_changed_extension, decode_extensionClass]
  exact changedArrow_rawUnit

theorem originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  exact arrow_ne_zero ((extensionClass_eq_zero_iff arrow).mp h)

theorem mappedClass_ne_zero : mappedClass ≠ 0 := by
  rw [mappedClass_eq_actual_changed_extension]
  exact fun h => changedArrow_ne_zero ((extensionClass_eq_zero_iff changedArrow).mp h)

theorem mappedClass_ne_original : mappedClass ≠ originalClass := by
  intro h
  have hr := congrArg (fun z => (decode z rawUnit).1) h
  rw [decode_mapped_rawUnit, decode_original_rawUnit] at hr
  norm_num at hr

theorem source_evaluation_kills_class :
    originalClass.mapExactFunctor (evalSource Base) = (0 : Ext.{0} A (0 : Base) 1) :=
  Ext.eq_zero_of_injective _

theorem target_evaluation_kills_class :
    originalClass.mapExactFunctor (evalTarget Base) = (0 : Ext.{0} (0 : Base) B 1) :=
  Ext.eq_zero_of_projective _

example :
    arrow rawUnit = (1, 2) ∧ coefficient (1, 2) = (3, 2) ∧
      (¬ ∃ s : (source Base).obj A ⟶ ComposableArrows.mk₁ arrow,
        s ≫ extensionProjection arrow = 𝟙 _) ∧
      originalClass ≠ 0 ∧ mappedClass ≠ 0 ∧ mappedClass ≠ originalClass ∧
      decode originalClass rawUnit = (1, 2) ∧ decode mappedClass rawUnit = (3, 2) ∧
      originalClass.mapExactFunctor (evalSource Base) = (0 : Ext.{0} A (0 : Base) 1) ∧
      originalClass.mapExactFunctor (evalTarget Base) = (0 : Ext.{0} (0 : Base) B 1) :=
  ⟨arrow_rawUnit, coefficient_rawValue, literal_extension_has_no_section,
    originalClass_ne_zero, mappedClass_ne_zero, mappedClass_ne_original,
    decode_original_rawUnit, decode_mapped_rawUnit, source_evaluation_kills_class,
    target_evaluation_kills_class⟩

end ArrowNonscalarExtensionTests
