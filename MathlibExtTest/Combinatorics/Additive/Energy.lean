/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import MathlibExt.Combinatorics.Additive.Energy

/-!
# Tests for energy under inversion and negation
-/

open scoped Pointwise

private def s : Finset (Multiplicative (ZMod 7)) :=
  {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}

private def t : Finset (Multiplicative (ZMod 7)) :=
  {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2}

/-- Inversion changes the second finset, and its energy with the first remains ten. -/
private theorem inv_energy : t⁻¹ ≠ t ∧ s.mulEnergy t⁻¹ = 10 := by
  refine ⟨by decide, ?_⟩
  rw [Finset.mulEnergy_inv_right]
  decide

/-- The energy of the first finset and the negated second finset is ten. -/
private theorem neg_energy : ({0, 1} : Finset (ZMod 7)).addEnergy (-{0, 1, 2}) = 10 := by
  rw [Finset.addEnergy_neg_right]
  decide

private def a : Finset (DihedralGroup 3) := {1, .sr 0}

private def b : Finset (DihedralGroup 3) := {.sr 2, .r 1}

/-- In the dihedral group of order six, inversion changes the energy from four to eight. -/
private theorem dihedral_inversion : a.mulEnergy b = 4 ∧ a.mulEnergy b⁻¹ = 8 := by
  decide
