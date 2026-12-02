/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussPrimitiveRoots

/-!
# Multiplicative order of a residue

For coprime `a` and `r`, the order of `a` in the unit group modulo `r` agrees with its
order computed in the multiplicative monoid `ZMod r`.
-/

public section

namespace MathlibExt.NumberTheory.GaussPrimitiveRoots

/-- **Order of a coprime residue.** If the natural numbers `a` and `r` are coprime, then
`mulOrdMod r a` equals the order of the residue of `a` in the multiplicative monoid
`ZMod r`. -/
theorem mulOrdMod_eq_orderOf_natCast {r a : ℕ} (h : a.Coprime r) :
    mulOrdMod r a = orderOf (a : ZMod r) := by
  rw [mulOrdMod, dite_eq_left h, ← orderOf_units, ZMod.coe_unitOfCoprime]

end MathlibExt.NumberTheory.GaussPrimitiveRoots
