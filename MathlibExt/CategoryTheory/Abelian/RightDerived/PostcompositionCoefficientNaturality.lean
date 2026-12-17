/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ResolutionComparison

/-!
# Coefficient naturality of ordinary right-derived postcomposition

For additive coefficient functors `F,F' : C ⥤ E`, a transformation `α : F ⟶ F'`
and an additive homology-preserving `G : E ⥤ D`, the canonical postcomposition
comparisons identify `Rⁿ(α ⋙ G)_X` with `G(Rⁿα_X)`. The square uses the same
injective resolution on both coefficient functors and the natural homology
comparison for its mapped complexes. Every arrow-isomorphism-invariant morphism
property transfers across this square.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uE vE uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F F' : C ⥤ E) [F.Additive] [F'.Additive] (α : F ⟶ F')
  (G : E ⥤ D) [G.Additive] [G.PreservesHomology]

/-- The forward postcomposition comparisons commute with an arbitrary
transformation of additive coefficient functors at every object and degree. -/
@[reassoc]
theorem rightDerivedCompIso_hom_naturality_coefficient_app (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerRight α G) n).app X ≫
        (F'.rightDerivedCompIso G n).hom.app X =
      (F.rightDerivedCompIso G n).hom.app X ≫ G.map ((NatTrans.rightDerived α n).app X) := by
  let I := injectiveResolution X
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let K' := (F'.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let t := (NatTrans.mapHomologicalComplex α (.up ℕ)).app I.cocomplex
  let B := HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n G
  have ht : (NatTrans.mapHomologicalComplex (whiskerRight α G) (.up ℕ)).app I.cocomplex =
      (G.mapHomologicalComplex (.up ℕ)).map t := by
    ext i
    rfl
  have hB : HomologicalComplex.homologyMap ((G.mapHomologicalComplex (.up ℕ)).map t) n ≫
      B.hom.app K' = B.hom.app K ≫ G.map (HomologicalComplex.homologyMap t n) :=
    B.hom.naturality t
  rw [rightDerivedCompIso_hom_app F' G n X, rightDerivedCompIso_hom_app F G n X]
  simp only [Category.assoc]
  change (NatTrans.rightDerived (whiskerRight α G) n).app X ≫
      (I.isoRightDerivedObj (F' ⋙ G) n).hom ≫ B.hom.app K' ≫
        G.map (I.isoRightDerivedObj F' n).inv =
    (I.isoRightDerivedObj (F ⋙ G) n).hom ≫ B.hom.app K ≫
      G.map (I.isoRightDerivedObj F n).inv ≫ G.map ((NatTrans.rightDerived α n).app X)
  calc
    _ = (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        (HomologicalComplex.homologyMap ((G.mapHomologicalComplex (.up ℕ)).map t) n ≫
          B.hom.app K') ≫ G.map (I.isoRightDerivedObj F' n).inv := by
      simpa only [Category.assoc, ht] using congrArg
        (fun f => f ≫ B.hom.app K' ≫ G.map (I.isoRightDerivedObj F' n).inv)
        (I.isoRightDerivedObj_hom_naturality_functor (whiskerRight α G) n)
    _ = (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        (B.hom.app K ≫ G.map (HomologicalComplex.homologyMap t n)) ≫
          G.map (I.isoRightDerivedObj F' n).inv :=
      congrArg (fun f => (I.isoRightDerivedObj (F ⋙ G) n).hom ≫ f ≫
        G.map (I.isoRightDerivedObj F' n).inv) hB
    _ = (I.isoRightDerivedObj (F ⋙ G) n).hom ≫ B.hom.app K ≫
        G.map (HomologicalComplex.homologyMap t n ≫ (I.isoRightDerivedObj F' n).inv) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (I.isoRightDerivedObj (F ⋙ G) n).hom ≫ B.hom.app K ≫
        G.map ((I.isoRightDerivedObj F n).inv ≫ (NatTrans.rightDerived α n).app X) :=
      congrArg (fun f => (I.isoRightDerivedObj (F ⋙ G) n).hom ≫ B.hom.app K ≫ G.map f)
        (I.isoRightDerivedObj_inv_naturality_functor α n)
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

/-- The canonical postcomposition comparison is natural in the additive
coefficient functor as an equality of natural transformations. -/
@[reassoc]
theorem rightDerivedCompIso_hom_naturality_coefficient (n : ℕ) :
    NatTrans.rightDerived (whiskerRight α G) n ≫ (F'.rightDerivedCompIso G n).hom =
      (F.rightDerivedCompIso G n).hom ≫ whiskerRight (NatTrans.rightDerived α n) G := by
  ext X
  exact rightDerivedCompIso_hom_naturality_coefficient_app F F' α G n X

/-- Any morphism property invariant under arrow isomorphisms transfers
between the derived mapped coefficient map and the mapped derived coefficient map. -/
theorem rightDerived_mapped_coefficient_property_iff
    (P : MorphismProperty D) [P.RespectsIso] (n : ℕ) (X : C) :
    P ((NatTrans.rightDerived (whiskerRight α G) n).app X) ↔
      P (G.map ((NatTrans.rightDerived α n).app X)) :=
  P.arrow_mk_iso_iff (Arrow.isoMk
    ((F.rightDerivedCompIso G n).app X) ((F'.rightDerivedCompIso G n).app X)
    (rightDerivedCompIso_hom_naturality_coefficient_app F F' α G n X).symm)

/-- Invertibility after an exact target functor is equivalent to invertibility
of the corresponding ordinary derived mapped coefficient map. -/
theorem rightDerived_mapped_coefficient_isIso_iff (n : ℕ) (X : C) :
    IsIso ((NatTrans.rightDerived (whiskerRight α G) n).app X) ↔
      IsIso (G.map ((NatTrans.rightDerived α n).app X)) := by
  simpa only [MorphismProperty.isomorphisms.iff] using
    rightDerived_mapped_coefficient_property_iff F F' α G (MorphismProperty.isomorphisms D) n X

end CategoryTheory.Functor
