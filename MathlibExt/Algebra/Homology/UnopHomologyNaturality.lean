/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Opposite

/-!
# Naturality of homology under unop
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

The comparison for a complex in an opposite category is the unop of
the native homology-op comparison. Its naturality equation is therefore
obtained by unopping the actual native homology-op naturality equation.
-/

@[expose] public section

universe u v w

open CategoryTheory Opposite

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- Unopping the actual complex map preserves the native homology-unop comparison. -/
@[reassoc]
lemma homologyUnop_hom_naturality
    {K L : HomologicalComplex Cᵒᵖ c} (f : K ⟶ L) (i : ι) :
    homologyMap ((unopFunctor C c).map f.op) i ≫ (K.homologyUnop i).hom =
      (L.homologyUnop i).hom ≫ (homologyMap f i).unop := by
  have h := congrArg Quiver.Hom.unop
    (homologyOp_hom_naturality ((unopFunctor C c).map f.op) i)
  simpa only [homologyUnop, unop_comp] using h.symm

/-- The inverse native homology-unop coordinate turns the original
homology map into the homology of the actual unop complex map. -/
@[reassoc]
lemma homologyMap_unop_comp_homologyUnop_inv
    {K L : HomologicalComplex Cᵒᵖ c} (f : K ⟶ L) (i : ι) :
    (homologyMap f i).unop ≫ (K.homologyUnop i).inv =
      (L.homologyUnop i).inv ≫ homologyMap ((unopFunctor C c).map f.op) i := by
  apply (cancel_mono (K.homologyUnop i).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [homologyUnop_hom_naturality, Iso.inv_hom_id_assoc]

end HomologicalComplex
