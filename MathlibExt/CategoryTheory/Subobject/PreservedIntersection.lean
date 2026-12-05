/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.IntersectionCone
public import MathlibExt.CategoryTheory.Subobject.SpecificPreservation

/-!
# Intersections preserved by a particular family limit

The mapped family retains the original indexing even when images coincide.
A comparison is earned from preservation of this actual wide-cospan diagram.
Its base-arrow equation identifies the actual target intersection subobject.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v' w

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
  [∀ A : D, CompleteSemilatticeInf (Subobject A)]
variable [∀ A : C, CompleteSemilatticeInf (Subobject A)]
variable (F : C ⥤ D) [F.Additive]
variable {ι : Type w} {X : C} (E : ι → C) (a : ∀ i, E i ⟶ X) [∀ i, Mono (a i)]
variable [∀ i, PreservesLimit (parallelPair (a i) 0) F]
variable [PreservesLimit (WidePullbackShape.wideCospan X E a) F]

/-- Mapped monicity is earned separately at each actual arrow's kernel. -/
instance mappedFamily_mono (i : ι) : Mono (F.map (a i)) :=
  mapped_mono_of_preserved_kernel F (a i)

def intersectionDiagramIso :
    WidePullbackShape.wideCospan X E a ⋙ F ≅
      WidePullbackShape.wideCospan (F.obj X) (fun i => F.obj (E i)) (fun i => F.map (a i)) :=
  WidePullbackShape.functorExt (Iso.refl _) (fun _ => Iso.refl _) (by intro i; simp)

/-- The mapped source cone has literal mapped base and component arrows. -/
def mappedIntersectionCone : WidePullbackCone (fun i => F.map (a i)) :=
  WidePullbackCone.mk (F.map (Subobject.arrowIntersection E a).arrow)
    (fun i => F.map (Subobject.arrowIntersectionProjection E a i)) (by
      intro i
      rw [← F.map_comp, Subobject.arrowIntersectionProjection_arrow])

/-- Native preservation and identity diagram charts earn the limit property. -/
def mappedIntersectionConeIsLimit : IsLimit (mappedIntersectionCone F E a) := by
  let s := F.mapCone (Subobject.arrowIntersectionCone E a)
  have hs := isLimitOfPreserves F (Subobject.arrowIntersectionConeIsLimit E a)
  let e := intersectionDiagramIso F E a
  have he := (IsLimit.postcomposeHomEquiv e s).1 hs
  refine IsLimit.ofIsoLimit he ?_
  exact WidePullbackCone.ext (Iso.refl _) (by simp [mappedIntersectionCone, e, s])
    (by intro i; simp [mappedIntersectionCone, e, s])

/-- The comparison comes from the two actual limit cones, rather than a prescribed Iso. -/
def preservedIntersectionIso :
    F.obj (Subobject.arrowIntersection E a : C) ≅
      (Subobject.arrowIntersection (fun i => F.obj (E i)) (fun i => F.map (a i)) : D) :=
  (mappedIntersectionConeIsLimit F E a).conePointUniqueUpToIso
    (Subobject.arrowIntersectionConeIsLimit _ _)

@[reassoc]
lemma preservedIntersectionIso_base :
    (preservedIntersectionIso F E a).hom ≫
        (Subobject.arrowIntersection (fun i => F.obj (E i)) (fun i => F.map (a i))).arrow =
      F.map (Subobject.arrowIntersection E a).arrow :=
  (mappedIntersectionConeIsLimit F E a).conePointUniqueUpToIso_hom_comp
    (Subobject.arrowIntersectionConeIsLimit _ _) none

@[reassoc]
lemma preservedIntersectionIso_π (i : ι) :
    (preservedIntersectionIso F E a).hom ≫
        Subobject.arrowIntersectionProjection (fun i => F.obj (E i)) (fun i => F.map (a i)) i =
      F.map (Subobject.arrowIntersectionProjection E a i) :=
  (mappedIntersectionConeIsLimit F E a).conePointUniqueUpToIso_hom_comp
    (Subobject.arrowIntersectionConeIsLimit _ _) (some i)

/-- The mapped intersection inclusion is mono because it is this Iso followed by a mono. -/
lemma mappedIntersection_arrow_mono : Mono (F.map (Subobject.arrowIntersection E a).arrow) := by
  rw [← preservedIntersectionIso_base F E a]
  infer_instance

lemma mappedIntersectionSubobject_eq :
    letI := mappedIntersection_arrow_mono F E a
    Subobject.mk (F.map (Subobject.arrowIntersection E a).arrow) =
      Subobject.arrowIntersection (fun i => F.obj (E i)) (fun i => F.map (a i)) := by
  dsimp only
  apply Subobject.mk_eq_of_comm _ (preservedIntersectionIso F E a)
  exact preservedIntersectionIso_base F E a

end CategoryTheory.Functor
