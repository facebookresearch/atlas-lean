/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FlatDimensionFormula

/-!
# Tests for the dimension formula for flat morphisms over a Dedekind base
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.FlatDimensionFormula

open CategoryTheory _root_.AlgebraicGeometry

universe u

/-- Over `ℤ`: a point of a flat `ℤ`-scheme of finite type lying over a prime `(p)` has
codimension one exactly when it is a generic point of the fibre over `(p)`. -/
example (X : Scheme.{0}) (g : X ⟶ Spec (.of ℤ)) [Flat g] [LocallyOfFiniteType g] (x : X)
    (hx : (g x).asIdeal ≠ ⊥) :
    ringKrullDim (X.presheaf.stalk x) = 1 ↔ ∀ y, y ⤳ x → g y = g x → y = x :=
  ringKrullDim_stalk_eq_one_iff_of_isDedekindDomain g x hx

/-- The dimension formula for a flat morphism, in unfolded form. -/
example {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) [IsNoetherianRing (Y.presheaf.stalk (f x))]
    [IsNoetherianRing (X.presheaf.stalk x)] :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) +
      ringKrullDim (X.presheaf.stalk x ⧸
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) :=
  ringKrullDim_stalk_eq_add_of_flat f x

/-- The bundled page statement, over `ℤ`. -/
example (X : Scheme.{0}) (g : X ⟶ Spec (.of ℤ)) [Flat g] [LocallyOfFiniteType g] (x : X)
    (h : ringKrullDim (X.presheaf.stalk x) ≤ 1) :
    (g x).asIdeal = ⊥ ∨ ∀ y, y ⤳ x → g y = g x → y = x :=
  (ringKrullDim_stalk_of_flat_of_isDedekindDomain g).2 x h

end MathlibExtTest.AlgebraicGeometry.FlatDimensionFormula
