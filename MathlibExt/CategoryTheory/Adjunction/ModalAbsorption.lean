/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Reflection and coreflection absorption

Adapted from `SyntheticGeometry/CategoryTheory/Cohesive/ModalAdjointTriple.lean`.

For an adjoint triple `F ⊣ G ⊣ H` with fully faithful `G`, the endofunctors
`R = F ⋙ G` and `K = H ⋙ G` satisfy `K ⋙ R ≅ K` and `R ⋙ K ≅ R`.
At each object the first unit is invertible exactly when the second counit is.

On the other category, full faithfulness of `F` gives
`(G ⋙ F) ⋙ (G ⋙ H) ≅ G ⋙ H`; full faithfulness of `H` gives
`(G ⋙ H) ⋙ (G ⋙ F) ≅ G ⋙ F`. The component formulas use the specified
adjunction units and counits.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor

namespace CategoryTheory.Adjunction.Triple

universe v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D} (q : Triple F G H)

section InnerFullyFaithful

variable [G.Full] [G.Faithful]

/-- For each object `X`, `IsIso (q.adj₁.unit.app X) ↔ IsIso (q.adj₂.counit.app X)`.
Both conditions characterize membership in the essential image of the fully faithful `G`. -/
theorem isIso_adj₁_unit_app_iff_isIso_adj₂_counit_app (X : C) :
    IsIso (q.adj₁.unit.app X) ↔ IsIso (q.adj₂.counit.app X) := by
  rw [q.adj₁.isIso_unit_app_iff_mem_essImage,
    q.adj₂.isIso_counit_app_iff_mem_essImage]

/-- The isomorphism `(H ⋙ G) ⋙ (F ⋙ G) ≅ H ⋙ G` has forward component
`G.map (q.adj₁.counit.app (H.obj X))` and inverse component
`q.adj₁.unit.app (G.obj (H.obj X))`. -/
def coreflectionReflectionIso :
    (H ⋙ G) ⋙ (F ⋙ G) ≅ H ⋙ G :=
  (Functor.associator H G (F ⋙ G)) ≪≫
    isoWhiskerLeft H q.adj₁.whiskerLeftRUnitIsoOfIsIsoCounit

/-- The forward component of `q.coreflectionReflectionIso` at `X` is
`G.map (q.adj₁.counit.app (H.obj X))`. -/
@[simp]
theorem coreflectionReflectionIso_hom_app (X : C) :
    (q.coreflectionReflectionIso.hom.app X) =
      G.map (q.adj₁.counit.app (H.obj X)) := by
  dsimp [coreflectionReflectionIso,
    Adjunction.whiskerLeftRUnitIsoOfIsIsoCounit]
  simp

/-- The inverse component of `q.coreflectionReflectionIso` at `X` is
`q.adj₁.unit.app (G.obj (H.obj X))`. -/
@[simp]
theorem coreflectionReflectionIso_inv_app (X : C) :
    q.coreflectionReflectionIso.inv.app X =
      q.adj₁.unit.app (G.obj (H.obj X)) := by
  apply (cancel_mono (q.coreflectionReflectionIso.hom.app X)).1
  rw [Iso.inv_hom_id_app, coreflectionReflectionIso_hom_app]
  exact (q.adj₁.right_triangle_components (H.obj X)).symm

/-- The isomorphism `(F ⋙ G) ⋙ (H ⋙ G) ≅ F ⋙ G` has forward component
`q.adj₂.counit.app (G.obj (F.obj X))`. -/
def reflectionCoreflectionIso :
    (F ⋙ G) ⋙ (H ⋙ G) ≅ F ⋙ G :=
  (Functor.associator F G (H ⋙ G)) ≪≫
    isoWhiskerLeft F q.adj₂.whiskerLeftLCounitIsoOfIsIsoUnit

/-- The forward component of `q.reflectionCoreflectionIso` at `X` is
`q.adj₂.counit.app (G.obj (F.obj X))`. -/
@[simp]
theorem reflectionCoreflectionIso_hom_app (X : C) :
    q.reflectionCoreflectionIso.hom.app X =
      q.adj₂.counit.app (G.obj (F.obj X)) := by
  dsimp [reflectionCoreflectionIso,
    Adjunction.whiskerLeftLCounitIsoOfIsIsoUnit]
  simp only [Category.id_comp, Category.comp_id, NatIso.isIso_inv_app]
  rw [Functor.map_inv, q.adj₂.inv_map_unit]

/-- The inverse component of `q.reflectionCoreflectionIso` at `X` is
`G.map (q.adj₂.unit.app (F.obj X))`. -/
@[simp]
theorem reflectionCoreflectionIso_inv_app (X : C) :
    q.reflectionCoreflectionIso.inv.app X = G.map (q.adj₂.unit.app (F.obj X)) := by
  rw [← cancel_mono (q.reflectionCoreflectionIso.hom.app X), Iso.inv_hom_id_app,
    reflectionCoreflectionIso_hom_app]
  exact (q.adj₂.left_triangle_components (F.obj X)).symm

end InnerFullyFaithful

section LeftFullyFaithful

variable [F.Full] [F.Faithful]

/-- With `F` fully faithful, `(G ⋙ F) ⋙ (G ⋙ H) ≅ G ⋙ H`,
with forward component `H.map (G.map (q.adj₁.counit.app X))`. -/
def outerCoreflectionReflectionIso :
    (G ⋙ F) ⋙ (G ⋙ H) ≅ G ⋙ H :=
  (Functor.associator G F (G ⋙ H)) ≪≫
    isoWhiskerLeft G ((Functor.associator F G H).symm ≪≫
      isoWhiskerRight (asIso q.adj₁.unit).symm H ≪≫ Functor.leftUnitor H)

/-- The forward component of `q.outerCoreflectionReflectionIso` at `X` is
`H.map (G.map (q.adj₁.counit.app X))`. -/
@[simp]
theorem outerCoreflectionReflectionIso_hom_app (X : D) :
    q.outerCoreflectionReflectionIso.hom.app X =
      H.map (G.map (q.adj₁.counit.app X)) := by
  have h : inv (q.adj₁.unit.app (G.obj X)) =
      G.map (q.adj₁.counit.app X) :=
    IsIso.inv_eq_of_hom_inv_id (q.adj₁.right_triangle_components X)
  dsimp [outerCoreflectionReflectionIso]
  simpa using congrArg H.map h

/-- The inverse component of `q.outerCoreflectionReflectionIso` at `X` is
`H.map (q.adj₁.unit.app (G.obj X))`. -/
@[simp]
theorem outerCoreflectionReflectionIso_inv_app (X : D) :
    q.outerCoreflectionReflectionIso.inv.app X = H.map (q.adj₁.unit.app (G.obj X)) := by
  rw [← cancel_mono (q.outerCoreflectionReflectionIso.hom.app X), Iso.inv_hom_id_app,
    outerCoreflectionReflectionIso_hom_app, ← H.map_comp, q.adj₁.right_triangle_components]
  exact (H.map_id _).symm

end LeftFullyFaithful

section RightFullyFaithful

variable [H.Full] [H.Faithful]

/-- With `H` fully faithful, `(G ⋙ H) ⋙ (G ⋙ F) ≅ G ⋙ F`,
with forward component `F.map (q.adj₂.counit.app (G.obj X))` and inverse component
`F.map (G.map (q.adj₂.unit.app X))`. -/
def outerReflectionCoreflectionIso :
    (G ⋙ H) ⋙ (G ⋙ F) ≅ G ⋙ F :=
  (Functor.associator G H (G ⋙ F)) ≪≫
    isoWhiskerLeft G ((Functor.associator H G F).symm ≪≫
      isoWhiskerRight (asIso q.adj₂.counit) F ≪≫ Functor.leftUnitor F)

/-- The forward component of `q.outerReflectionCoreflectionIso` at `X` is
`F.map (q.adj₂.counit.app (G.obj X))`. -/
@[simp]
theorem outerReflectionCoreflectionIso_hom_app (X : D) :
    q.outerReflectionCoreflectionIso.hom.app X =
      F.map (q.adj₂.counit.app (G.obj X)) := by
  dsimp [outerReflectionCoreflectionIso]
  simp

/-- The inverse component of `q.outerReflectionCoreflectionIso` at `X` is
`F.map (G.map (q.adj₂.unit.app X))`. -/
@[simp]
theorem outerReflectionCoreflectionIso_inv_app (X : D) :
    q.outerReflectionCoreflectionIso.inv.app X =
      F.map (G.map (q.adj₂.unit.app X)) := by
  have h : inv (q.adj₂.counit.app (G.obj X)) = G.map (q.adj₂.unit.app X) :=
    IsIso.inv_eq_of_inv_hom_id (q.adj₂.left_triangle_components X)
  dsimp [outerReflectionCoreflectionIso]
  simpa using congrArg F.map h

end RightFullyFaithful

end CategoryTheory.Adjunction.Triple
