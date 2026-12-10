/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Additivity of the native scalar-extension functor

Restriction of scalars is already additive. The original native adjunction
therefore proves additivity of scalar extension, with no flatness premise.
The instance lets the native extension functor act on mixed complexes.
-/

@[expose] public section

namespace ModuleCat

universe u₁ u₂

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S]

/-- Native extension of scalars is additive because its native right adjoint
is additive. -/
instance instExtendScalarsAdditive (f : R →+* S) : (extendScalars f).Additive :=
  (extendRestrictScalarsAdj f).left_adjoint_additive

end ModuleCat
