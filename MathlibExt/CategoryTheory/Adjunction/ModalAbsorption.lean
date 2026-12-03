/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Absolute modal absorption from an adjoint triple

For an actual adjoint triple `F ⊣ G ⊣ H`, full faithfulness of the middle embedding
identifies the fixed objects of the induced reflection and coreflection. The two
composites of these endofunctors absorb one another, with explicit unit and counit
maps. When an outer adjoint is fully faithful, its corresponding absorption law
holds on the other category instead.

These are ordinary categorical consequences. No topos, finite-limit preservation,
scalar object or higher cohesive structure is assumed. In particular, a reflective
shape functor is not required to preserve pullbacks.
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

/-- A fully faithful middle embedding has the same reflective and coreflective
fixed objects. Both conditions characterize its essential image. -/
theorem unit_isIso_iff_counit_isIso (X : C) :
    IsIso (q.adj₁.unit.app X) ↔ IsIso (q.adj₂.counit.app X) := by
  rw [q.adj₁.isIso_unit_app_iff_mem_essImage,
    q.adj₂.isIso_counit_app_iff_mem_essImage]

/-- Reflection after coreflection absorbs to coreflection. The comparison uses
the actual invertible counit `F G ⟶ 1` of the first adjunction. -/
def coreflectionReflectionIso :
    (H ⋙ G) ⋙ (F ⋙ G) ≅ H ⋙ G :=
  (Functor.associator H G (F ⋙ G)) ≪≫
    isoWhiskerLeft H q.adj₁.whiskerLeftRUnitIsoOfIsIsoCounit

/-- The absorption map for reflection after coreflection is the embedded first
counit. -/
@[simp]
theorem coreflectionReflectionIso_hom_app (X : C) :
    (q.coreflectionReflectionIso.hom.app X) =
      G.map (q.adj₁.counit.app (H.obj X)) := by
  dsimp [coreflectionReflectionIso,
    Adjunction.whiskerLeftRUnitIsoOfIsIsoCounit]
  simp

/-- The inverse absorption map is precisely the reflection unit on the
coreflected object. -/
@[simp]
theorem coreflectionReflectionIso_inv_app (X : C) :
    q.coreflectionReflectionIso.inv.app X =
      q.adj₁.unit.app (G.obj (H.obj X)) := by
  apply (cancel_mono (q.coreflectionReflectionIso.hom.app X)).1
  rw [Iso.inv_hom_id_app, coreflectionReflectionIso_hom_app]
  exact (q.adj₁.right_triangle_components (H.obj X)).symm

/-- Coreflection after reflection absorbs to reflection. The comparison uses
the actual invertible unit `1 ⟶ H G` of the second adjunction. -/
def reflectionCoreflectionIso :
    (F ⋙ G) ⋙ (H ⋙ G) ≅ F ⋙ G :=
  (Functor.associator F G (H ⋙ G)) ≪≫
    isoWhiskerLeft F q.adj₂.whiskerLeftLCounitIsoOfIsIsoUnit

/-- The absorption map for coreflection after reflection is the coreflection
counit on the reflected object. -/
@[simp]
theorem reflectionCoreflectionIso_hom_app (X : C) :
    q.reflectionCoreflectionIso.hom.app X =
      q.adj₂.counit.app (G.obj (F.obj X)) := by
  dsimp [reflectionCoreflectionIso,
    Adjunction.whiskerLeftLCounitIsoOfIsIsoUnit]
  simp only [Category.id_comp, Category.comp_id, NatIso.isIso_inv_app]
  rw [Functor.map_inv, q.adj₂.inv_map_unit]

end InnerFullyFaithful

section LeftFullyFaithful

variable [F.Full] [F.Faithful]

/-- On the other category, reflection after coreflection absorbs to reflection
when the left outer adjoint is fully faithful. -/
def outerCoreflectionReflectionIso :
    (G ⋙ F) ⋙ (G ⋙ H) ≅ G ⋙ H :=
  (Functor.associator G F (G ⋙ H)) ≪≫
    isoWhiskerLeft G ((Functor.associator F G H).symm ≪≫
      isoWhiskerRight (asIso q.adj₁.unit).symm H ≪≫ Functor.leftUnitor H)

/-- The preceding comparison is reflection applied to the coreflection counit,
the canonical compatibility map between the two modalities. -/
@[simp]
theorem outerCoreflectionReflectionIso_hom_app (X : D) :
    q.outerCoreflectionReflectionIso.hom.app X =
      H.map (G.map (q.adj₁.counit.app X)) := by
  have h : inv (q.adj₁.unit.app (G.obj X)) =
      G.map (q.adj₁.counit.app X) :=
    IsIso.inv_eq_of_hom_inv_id (q.adj₁.right_triangle_components X)
  dsimp [outerCoreflectionReflectionIso]
  simpa using congrArg H.map h

end LeftFullyFaithful

section RightFullyFaithful

variable [H.Full] [H.Faithful]

/-- On the other category, coreflection after reflection absorbs to coreflection
when the right outer adjoint is fully faithful. -/
def outerReflectionCoreflectionIso :
    (G ⋙ H) ⋙ (G ⋙ F) ≅ G ⋙ F :=
  (Functor.associator G H (G ⋙ F)) ≪≫
    isoWhiskerLeft G ((Functor.associator H G F).symm ≪≫
      isoWhiskerRight (asIso q.adj₂.counit) F ≪≫ Functor.leftUnitor F)

/-- The forward comparison is the embedded second counit. -/
@[simp]
theorem outerReflectionCoreflectionIso_hom_app (X : D) :
    q.outerReflectionCoreflectionIso.hom.app X =
      F.map (q.adj₂.counit.app (G.obj X)) := by
  dsimp [outerReflectionCoreflectionIso]
  simp

/-- The inverse comparison is coreflection applied to the reflection unit.
Thus this canonical compatibility map is invertible. -/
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
