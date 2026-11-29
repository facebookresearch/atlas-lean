/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothDedekindClosedFibreDVR

/-!
# Tests for local rings of smooth schemes over a Dedekind base at generic points of closed fibres
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SmoothDedekindClosedFibreDVR

open CategoryTheory _root_.AlgebraicGeometry

universe u

/-- The scheme statement, in unfolded form. -/
example {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDedekindDomain R] (f : X ⟶ Spec R) [Smooth f]
    {η : X} (hmax : (f η).asIdeal.IsMaximal) (hne : (f η).asIdeal ≠ ⊥)
    (hgen : ∀ y, y ⤳ η → f y = f η → y = η) :
    haveI := isDomain_stalk_of_smooth f η
    IsDiscreteValuationRing (X.presheaf.stalk η) :=
  (isDiscreteValuationRing_and_isFractionRing_stalk_of_smooth_of_generic_closedFiber f hmax hne
    hgen).1

end MathlibExtTest.AlgebraicGeometry.SmoothDedekindClosedFibreDVR
