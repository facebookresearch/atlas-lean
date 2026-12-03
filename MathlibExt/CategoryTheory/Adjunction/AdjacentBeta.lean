/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from
`SyntheticGeometry/CategoryTheory/Cohesive/AdjointTripleBeta.lean`.
Author: Tsutomu Okano. Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Transposition across adjacent adjunctions

For chosen adjunctions `F ⊣ G ⊣ H`, transposition across their composite followed by the
second counit is precomposition with the first unit. This is a consequence of naturality
and the triangle identities in an arbitrary category.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D}

/-- For `q : F ⊣ G` and `p : G ⊣ H`, the composite transpose satisfies
`(q.comp p).homEquiv X Y f ≫ p.counit.app Y = q.unit.app X ≫ f`. -/
@[reassoc]
theorem adjacent_homEquiv_comp_counit (q : F ⊣ G) (p : G ⊣ H)
    {X Y : C} (f : G.obj (F.obj X) ⟶ Y) :
    (q.comp p).homEquiv X Y f ≫ p.counit.app Y = q.unit.app X ≫ f := by
  rw [comp_homEquiv]
  change q.homEquiv X _ (p.homEquiv _ Y f) ≫ p.counit.app Y = q.unit.app X ≫ f
  rw [homEquiv_apply, homEquiv_apply, G.map_comp]
  simp only [Category.assoc]
  rw [p.counit_naturality f]
  rw [← Category.assoc (G.map (p.unit.app (F.obj X))) (p.counit.app _) f,
    p.left_triangle_components (F.obj X)]
  simp

end CategoryTheory.Adjunction
