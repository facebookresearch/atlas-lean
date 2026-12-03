/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.CategoryTheory.Filtration.Basic
public import MathlibExt.Algebra.Homology.FirstQuadrantFiltration
public import MathlibExt.Algebra.Homology.PartialTotalFunctor

/-!
# Filtration packaging of the canonical partial-total tower

The existing partial-total stages and their monomorphisms into the total complex define
an increasing filtration. This packages the canonical maps as subobjects without a second
stage complex or differential. Degreewise completeness uses the retained-cell retraction
under preadditivity and finite coproducts, without an abelian hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The partial-total inclusions, packaged as an increasing filtration of the full total. -/
noncomputable def horizontalTotalFiltration :
    CategoryTheory.Filtration (K.total (ComplexShape.down ℕ)) ℕ where
  toMonoOver :=
    { obj := fun p => MonoOver.mk (K.partialTotalι p)
      map := fun {_ _} f => MonoOver.homMk (K.partialTotalMap (leOfHom f))
        (K.partialTotalMap_comp_partialTotalι (leOfHom f))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }

omit [HasZeroObject C] in
/-- The underlying stage diagram is exactly the canonical partial-total functor. -/
@[simp]
theorem horizontalTotalFiltration_diagram_eq :
    (horizontalTotalFiltration K).diagram = K.partialTotalFunctor := by
  rfl

omit [HasZeroObject C] in
/-- The degree-p subobject inclusion is the canonical partial-total inclusion. -/
@[simp]
theorem horizontalTotalFiltration_ι_app (p : ℕ) :
    (horizontalTotalFiltration K).ι.app p = K.partialTotalι p := rfl

omit [HasZeroObject C] in
/-- The packaged natural stage is the canonical partial total. -/
@[simp]
theorem horizontalTotalFiltration_diagram_obj (p : ℕ) :
    (horizontalTotalFiltration K).diagram.obj p = K.partialTotal p := rfl

omit [HasZeroObject C] in
/-- The subobject carrier of each packaged stage is the canonical partial total. -/
@[simp]
theorem horizontalTotalFiltration_toMonoOver_obj_left (p : ℕ) :
    ((horizontalTotalFiltration K).toMonoOver.obj p).obj.left = K.partialTotal p := rfl

omit [HasZeroObject C] in
/-- The packaged transition is the canonical inclusion between partial totals. -/
theorem horizontalTotalFiltration_diagram_map {p q : ℕ} (h : p ≤ q) :
    (horizontalTotalFiltration K).diagram.map (homOfLE h) = K.partialTotalMap h := rfl

/-- Once n≤p, evaluation of the packaged stage inclusion is an isomorphism in degree n. -/
noncomputable def horizontalTotalFiltrationEvalIsoOfLE (p n : ℕ) (h : n ≤ p) :
    ((horizontalTotalFiltration K).obj p).X n ≅ (K.total (ComplexShape.down ℕ)).X n :=
  partialTotalXIsoOfLE K p n h

@[simp]
theorem horizontalTotalFiltrationEvalIsoOfLE_hom (p n : ℕ) (h : n ≤ p) :
    (horizontalTotalFiltrationEvalIsoOfLE K p n h).hom =
      ((horizontalTotalFiltration K).ι.app p).f n := rfl

end HomologicalComplex₂

end
