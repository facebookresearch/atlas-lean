/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.ArrowDegreeShiftLinear
import MathlibExtTest.CategoryTheory.Abelian.Ext.ArrowNonscalarExtensionTests

meta import Mathlib.Tactic.NormNum

/-!
# A scalar multiple of the nonscalar arrow coefficient map

The actual coefficient map is `-2` times `(x,y) ↦ (x+y,y)`. The native
Ext coefficient map sends the original nonsplit arrow class to a class
whose linear coordinate reads `(-6,-4)` on the original raw unit. The
coordinate and nonzero class are consequences of the actual map and
linear comparison, rather than inputs to them.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.ArrowVertex ArrowNonscalarExtensionTests

namespace ArrowLinearNonscalarExtensionTests

local instance : HasExt.{1} (Diagrams Base) := HasExt.standard _

def scaledCoefficient : B ⟶ B := (-2 : ℚ) • coefficient

def scaledClass : Ext.{1} ((source Base).obj A) ((target Base).obj B) 1 :=
  originalClass.comp (Ext.mk₀ ((target Base).map scaledCoefficient)) (add_zero 1)

-- This is the composition of the new coordinate with the native degree-zero
-- linear equivalence; no second public coordinate constructor is needed.
private def linearReader :
    Ext.{1} ((source Base).obj A) ((target Base).obj B) 1 →ₗ[ℚ] (A ⟶ B) :=
  (Ext.linearEquiv₀ (R := ℚ)).toLinearMap.comp
    (degreeShiftLinearEquiv ℚ A B 0).toLinearMap

theorem scaledCoefficient_rawValue : scaledCoefficient (1, 2) = (-6, -4) := by
  norm_num [scaledCoefficient, coefficient, smul_eq_mul]

theorem scaledClass_eq : scaledClass = (-2 : ℚ) • mappedClass := by
  change originalClass.comp
      (Ext.mk₀ ((target Base).map ((-2 : ℚ) • coefficient))) (add_zero 1) =
    (-2 : ℚ) • originalClass.comp
      (Ext.mk₀ ((target Base).map coefficient)) (add_zero 1)
  rw [Functor.map_smul, Ext.mk₀_smul, Ext.comp_smul]

theorem linearReader_mapped_rawUnit : linearReader mappedClass rawUnit = (3, 2) :=
  decode_mapped_rawUnit

theorem linearReader_scaled_rawUnit : linearReader scaledClass rawUnit = (-6, -4) := by
  rw [scaledClass_eq, map_smul]
  change (-2 : ℚ) • (linearReader mappedClass rawUnit) = (-6, -4)
  rw [linearReader_mapped_rawUnit]
  norm_num [smul_eq_mul]

theorem scaledClass_ne_zero : scaledClass ≠ 0 := by
  intro h
  have hv := congrArg (fun z => (linearReader z rawUnit).1) h
  rw [linearReader_scaled_rawUnit] at hv
  rw [map_zero] at hv
  change (-6 : ℚ) = 0 at hv
  norm_num at hv

example : scaledCoefficient (1, 2) = (-6, -4) ∧
    linearReader scaledClass rawUnit = (-6, -4) ∧ scaledClass ≠ 0 :=
  ⟨scaledCoefficient_rawValue, linearReader_scaled_rawUnit, scaledClass_ne_zero⟩

end ArrowLinearNonscalarExtensionTests
