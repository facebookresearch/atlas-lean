/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Morphisms.FlatDedekind

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

example {R : Type u} [CommRing R] [IsDedekindDomain R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsFinite f] [IsReduced X]
    (hdom : ∀ Z ∈ irreducibleComponents X, ∀ x : X, IsGenericPoint x Z →
      f x = genericPoint (Spec (.of R))) :
    Flat f :=
  Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents f hdom

example {R : Type u} [CommRing R] [IsDomain R] {r : R} (hr : r ≠ 0) :
    genericPoint (Spec (.of R)) ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) :=
  genericPoint_mem_basicOpen_ΓSpecIso_inv_of_ne_zero hr

-- The identity of `Spec R`: its only irreducible component is the whole space.
example {R : Type u} [CommRing R] [IsDedekindDomain R] : Flat (𝟙 (Spec (.of R))) := by
  refine Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents _
    fun Z hZ x hx ↦ ?_
  obtain rfl : Z = Set.univ :=
    Set.eq_univ_of_univ_subset (hZ.2 (IrreducibleSpace.isIrreducible_univ _) (Set.subset_univ Z))
  exact hx.eq (genericPoint_spec _)
