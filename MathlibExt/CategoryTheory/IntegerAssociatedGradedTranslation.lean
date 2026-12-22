/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.IntegerAssociatedGraded
meta import Lean.Elab.Tactic.Omega

/-!
# Integer translation of associated grades

Translating an original decreasing diagram by a gives the associated
graded object reindexed by p ↦ p + a. The comparison uses the explicit
isomorphism between the two adjacent source indices, the native arrow
cokernel functor, and the native reindexing of graded objects. It retains
the original quotient projection and is natural in every diagram map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

/-- Translation of the actual decreasing integer index category. -/
def integerAssociatedGradedTranslationIndex (a : ℤ) : ℤᵒᵖ ⥤ ℤᵒᵖ :=
  (show Monotone (fun p : ℤ => p + a) from fun _ _ h => add_le_add_right h a).functor.op

/-- The adjacent translated arrow and the shifted original arrow have their actual index Iso. -/
def integerAssociatedGradedTranslationStepIso (G : ℤᵒᵖ ⥤ C) (a p : ℤ) :
    Arrow.mk ((integerAssociatedGradedTranslationIndex a ⋙ G).map
      (integerAssociatedGradedStep p)) ≅
      Arrow.mk (G.map (integerAssociatedGradedStep (p + a))) := by
  let e : (op ((p + 1) + a) : ℤᵒᵖ) ≅ op ((p + a) + 1) :=
    eqToIso (congrArg op (show (p + 1) + a = (p + a) + 1 by omega))
  exact Arrow.isoMk (G.mapIso e) (Iso.refl _) (by
    change G.map e.hom ≫ G.map (integerAssociatedGradedStep (p + a)) =
      G.map ((integerAssociatedGradedTranslationIndex a).map
        (integerAssociatedGradedStep p)) ≫ 𝟙 _
    calc
      G.map e.hom ≫ G.map (integerAssociatedGradedStep (p + a)) =
          G.map (e.hom ≫ integerAssociatedGradedStep (p + a)) :=
        (G.map_comp _ _).symm
      _ = G.map ((integerAssociatedGradedTranslationIndex a).map
          (integerAssociatedGradedStep p)) := congrArg G.map (Subsingleton.elim _ _)
      _ = G.map ((integerAssociatedGradedTranslationIndex a).map
          (integerAssociatedGradedStep p)) ≫ 𝟙 _ := (Category.comp_id _).symm)

/-- Associated grading commutes with translation through the native graded reindexing. -/
def integerAssociatedGradedTranslationIso (G : ℤᵒᵖ ⥤ C) (a : ℤ) :
    (integerAssociatedGradedFunctor C).obj (integerAssociatedGradedTranslationIndex a ⋙ G) ≅
      (GradedObject.comap C (fun p : ℤ => p + a)).obj
        ((integerAssociatedGradedFunctor C).obj G) :=
  GradedObject.isoMk _ _ (fun p =>
    (coker (C := C)).mapIso (integerAssociatedGradedTranslationStepIso G a p))

/-- The comparison preserves the quotient projection from the same original diagram object. -/
@[reassoc]
theorem integerAssociatedGradedTranslation_projection (G : ℤᵒᵖ ⥤ C) (a p : ℤ) :
    integerAssociatedGradedProjection (integerAssociatedGradedTranslationIndex a ⋙ G) p ≫
        (integerAssociatedGradedTranslationIso G a).hom p =
      integerAssociatedGradedProjection G (p + a) := by
  have h := ((coker.π (C := C)).naturality
    (integerAssociatedGradedTranslationStepIso G a p).hom).symm
  change integerAssociatedGradedProjection (integerAssociatedGradedTranslationIndex a ⋙ G) p ≫
    (integerAssociatedGradedTranslationIso G a).hom p =
      𝟙 (G.obj (op (p + a))) ≫ integerAssociatedGradedProjection G (p + a) at h
  simpa only [Category.id_comp] using h

/-- Translation is natural in arbitrary, possibly noninvertible original diagram maps. -/
theorem integerAssociatedGradedTranslation_naturality {G H : ℤᵒᵖ ⥤ C}
    (η : G ⟶ H) (a : ℤ) :
    (integerAssociatedGradedFunctor C).map
        (Functor.whiskerLeft (integerAssociatedGradedTranslationIndex a) η) ≫
        (integerAssociatedGradedTranslationIso H a).hom =
      (integerAssociatedGradedTranslationIso G a).hom ≫
        (GradedObject.comap C (fun p : ℤ => p + a)).map
          ((integerAssociatedGradedFunctor C).map η) := by
  funext p
  apply (cancel_epi
    (integerAssociatedGradedProjection (integerAssociatedGradedTranslationIndex a ⋙ G) p)).1
  change integerAssociatedGradedProjection (integerAssociatedGradedTranslationIndex a ⋙ G) p ≫
      ((integerAssociatedGradedFunctor C).map
          (Functor.whiskerLeft (integerAssociatedGradedTranslationIndex a) η) p ≫
        (integerAssociatedGradedTranslationIso H a).hom p) =
    integerAssociatedGradedProjection (integerAssociatedGradedTranslationIndex a ⋙ G) p ≫
      ((integerAssociatedGradedTranslationIso G a).hom p ≫
        (integerAssociatedGradedFunctor C).map η (p + a))
  rw [← Category.assoc, integerAssociatedGradedProjection_map, Category.assoc,
    integerAssociatedGradedTranslation_projection, ← Category.assoc,
    integerAssociatedGradedTranslation_projection, integerAssociatedGradedProjection_map]

end CategoryTheory
