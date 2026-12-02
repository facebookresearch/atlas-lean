/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothComponents

/-!
# Tests for irreducible components of smooth schemes
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SmoothComponents

open _root_.AlgebraicGeometry

universe u

/-- The local rings of a scheme smooth over a field are regular local rings, hence domains. -/
example (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧ IsDomain (X.presheaf.stalk x) :=
  ⟨isRegularLocalRing_stalk_of_smooth f x, isDomain_stalk_of_smooth f x⟩

/-- The irreducible components of a scheme smooth over a field are open. -/
example (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [Smooth f] (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) : IsOpen Z :=
  (isClopen_of_mem_irreducibleComponents_of_smooth f hZ).isOpen

/-- The irreducible components of a scheme smooth over a field are its connected components. -/
example (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) :
    connectedComponent x = irreducibleComponent x :=
  connectedComponent_eq_irreducibleComponent_of_smooth f x

/-- In a scheme smooth over a field, two irreducible components through a point coincide. -/
example (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [Smooth f] (Z Z' : Set X)
    (hZ : Z ∈ irreducibleComponents X) (hZ' : Z' ∈ irreducibleComponents X) (x : X) (hx : x ∈ Z)
    (hx' : x ∈ Z') : Z = Z' :=
  have := isDomain_stalk_of_smooth f
  eq_of_mem_irreducibleComponents_of_mem hZ hZ' hx hx'

/-- The same over a discrete valuation ring, which is a regular ring. -/
example (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R] (X : Scheme.{u})
    (f : X ⟶ Spec R) [Smooth f] (x : X) : connectedComponent x = irreducibleComponent x :=
  connectedComponent_eq_irreducibleComponent_of_smooth f x

end MathlibExtTest.AlgebraicGeometry.SmoothComponents
