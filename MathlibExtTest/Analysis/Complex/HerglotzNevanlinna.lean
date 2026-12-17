/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HerglotzNevanlinna
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Herglotz–Nevanlinna functions

* the identity, the constant `i` and `z ↦ -1/z` satisfy the definition;
* so does a function that agrees with the identity on the upper half-plane, whatever its other
  values;
* in the strict convention the constant `1` fails it, and so does `z ↦ -z`.
-/

namespace MathlibExtTest.Analysis.Complex.HerglotzNevanlinna

open MathlibExt.Analysis.Complex MathlibExt.Geometry.LimitingHodgeStructures

-- The point `i` of the upper half-plane.
private def pointI : upperHalfPlane := (⟨Complex.I, by simp⟩ : {z : ℂ | 0 < z.im})

-- The identity satisfies the definition.
example : IsHerglotzNevanlinna id :=
  fun z ↦ ⟨⟨_, hasFDerivAt_id _⟩, z.2⟩

-- So does the constant `i`.
example : IsHerglotzNevanlinna fun _ ↦ Complex.I :=
  fun _ ↦ ⟨⟨0, hasFDerivAt_const _ _⟩, by simp⟩

-- So does the map `z ↦ -1/z`.
example : IsHerglotzNevanlinna fun z ↦ -z⁻¹ := by
  intro z
  have hz : z.1 ≠ 0 := fun h ↦ by simpa [h] using z.2
  refine ⟨⟨_, (HasDerivAt.neg (hasDerivAt_inv hz)).hasFDerivAt⟩, ?_⟩
  have hpos : 0 < Complex.normSq z.1 := Complex.normSq_pos.2 hz
  have him : 0 < z.1.im := z.2
  simpa [Complex.inv_im, neg_div] using div_pos him hpos

-- Values off the upper half-plane play no role.
example : IsHerglotzNevanlinna fun z ↦ if 0 < z.im then z else 0 := by
  intro z
  have him : 0 < z.1.im := z.2
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨⟨_, (hasFDerivAt_id z.1).congr_of_eventuallyEq ?_⟩, by simp [him]⟩
  filter_upwards [hopen.mem_nhds him] with w hw
  simp [hw]

-- In the strict convention a real constant fails the definition.
example : ¬ IsHerglotzNevanlinna fun _ ↦ 1 := by
  intro h
  simpa using (h pointI).2

-- The map `z ↦ -z` sends `i` to the lower half-plane.
example : ¬ IsHerglotzNevanlinna fun z ↦ -z := by
  intro h
  have := (h pointI).2
  norm_num [pointI] at this

end MathlibExtTest.Analysis.Complex.HerglotzNevanlinna
