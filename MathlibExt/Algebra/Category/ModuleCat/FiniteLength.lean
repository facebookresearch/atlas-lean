/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.Length

/-!
# The native full subcategory of finite-length modules

For any ring, finite-length modules form an object property in ModuleCat. Its native full
subcategory inherits the category, preadditive and scalar-linear structures. The property
is invariant under module isomorphisms and contains a zero object. The scalar ring and
module carrier universes are independent; no Noetherian-ring hypothesis is imposed.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- Finite module length as a native object property, for any ring and an independent
module carrier universe. The property concerns length over R, not cardinal finiteness. -/
def finiteLengthProperty : ObjectProperty (ModuleCat.{v} R) :=
  fun M => IsFiniteLength R M

/-- The native full subcategory of finite-length modules over an arbitrary ring. Its
preadditive and R-linear structures are inherited from ModuleCat in the same carrier world. -/
abbrev FiniteLength := (finiteLengthProperty.{u, v} R).FullSubcategory

instance finiteLengthProperty_closedUnderIsomorphisms :
    (finiteLengthProperty.{u, v} R).IsClosedUnderIsomorphisms where
  of_iso e h := e.toLinearEquiv.isFiniteLength h

instance finiteLengthProperty_containsZero : (finiteLengthProperty.{u, v} R).ContainsZero where
  exists_zero := by
    refine ⟨(0 : ModuleCat.{v} R), isZero_zero _, ?_⟩
    change IsFiniteLength R (0 : ModuleCat.{v} R)
    apply Module.length_ne_top_iff.mp
    have hl : Module.length R (0 : ModuleCat.{v} R) = 0 :=
      Module.length_eq_zero_iff.mpr
        (ModuleCat.isZero_iff_subsingleton.mp (isZero_zero (ModuleCat.{v} R)))
    intro ht
    exact (by simp : (0 : ENat) ≠ ⊤) (hl.symm.trans ht)

end ModuleCat
