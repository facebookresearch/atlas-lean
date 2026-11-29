/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.GroupTheory.NormalizedCocycleExtension
import Mathlib.Data.ZMod.Basic

/-! A nontrivial normalized cocycle on C₂ gives an element of order four in its extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NormalizedCocycleConcreteExtension
open NormalizedCocycleExtension

private abbrev G := Multiplicative (ZMod 2)
private abbrev A := Multiplicative (ZMod 2)

private def c : NormalizedCocycle G A where
  cocycle g h := if g = 1 ∨ h = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  one_left := by decide
  one_right := by decide
  cocycle_assoc := by decide

private def x : Extension c := ⟨Multiplicative.ofAdd (1 : ZMod 2), 1⟩

example : Group (Extension c) := inferInstance
example : (extension c).IsCentral := isCentral c
example : (x * x).base = 1 := by decide
example : (x * x).coeff = Multiplicative.ofAdd (1 : ZMod 2) := by decide
example : x * x ≠ 1 := by decide
example : x * x * x * x = 1 := by decide
example : x⁻¹ * x = 1 := by decide
example : (x * x) * x = x * (x * x) := mul_assoc _ _ _

end NormalizedCocycleConcreteExtension
