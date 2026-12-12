/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ResolutionComparison
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact target naturality of native resolution readers

A raw chain map into the mapped complex of any supplied projective
resolution gives a homology reader into the left-derived object. Exact
target postcomposition transports this reader through the native homology
and resolution-comparison maps. The comparison of source complexes may
itself be a raw chain map; no isomorphism or quasi-isomorphism is required.

The statement uses the actual native computing isomorphisms and does not
define a comparison factory or assume a reader equality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uE vE uE' vE'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasProjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {E' : Type uE'} [Category.{vE'} E'] [Abelian E']
  {X : C} (P : ProjectiveResolution X) (G : C ⥤ E) [G.Additive]
  (H : E ⥤ E') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- A raw map into a supplied resolution model is natural under exact
target postcomposition through its canonical homology and computing maps. -/
theorem homologyReader_postcomposition_naturality
    {T : ChainComplex E ℕ} {T' : ChainComplex E' ℕ}
    (d : T ⟶ (G.mapHomologicalComplex (.down ℕ)).obj P.complex)
    (d' : T' ⟶ ((G ⋙ H).mapHomologicalComplex (.down ℕ)).obj P.complex)
    (t : (H.mapHomologicalComplex (.down ℕ)).obj T ⟶ T')
    (hd : (H.mapHomologicalComplex (.down ℕ)).map d = t ≫ d') (n : ℕ) :
    H.map (homologyMap d n ≫ (P.isoLeftDerivedObj G n).inv) ≫
      H.map (P.isoLeftDerivedObj G n).hom ≫
        ((mapHomologyFunctorIso n H).app
          ((G.mapHomologicalComplex (.down ℕ)).obj P.complex)).inv ≫
            (P.isoLeftDerivedObj (G ⋙ H) n).inv =
      ((mapHomologyFunctorIso n H).app T).inv ≫ homologyMap t n ≫
        homologyMap d' n ≫ (P.isoLeftDerivedObj (G ⋙ H) n).inv := by
  let M := (G.mapHomologicalComplex (.down ℕ)).obj P.complex
  let A := P.isoLeftDerivedObj G n
  let A' := P.isoLeftDerivedObj (G ⋙ H) n
  let η := mapHomologyFunctorIso (c := ComplexShape.down ℕ) n H
  have hA : H.map A.inv ≫ H.map A.hom = 𝟙 (H.obj (M.homology n)) := by
    rw [← H.map_comp, A.inv_hom_id, H.map_id]
  have hn : H.map (homologyMap d n) ≫ (η.app M).inv =
      (η.app T).inv ≫ homologyMap ((H.mapHomologicalComplex (.down ℕ)).map d) n :=
    η.inv.naturality d
  change H.map (homologyMap d n ≫ A.inv) ≫ H.map A.hom ≫ (η.app M).inv ≫ A'.inv =
    (η.app T).inv ≫ homologyMap t n ≫ homologyMap d' n ≫ A'.inv
  calc
    _ = H.map (homologyMap d n) ≫ H.map A.inv ≫ H.map A.hom ≫
        (η.app M).inv ≫ A'.inv := by rw [H.map_comp]; simp only [Category.assoc]
    _ = H.map (homologyMap d n) ≫ (η.app M).inv ≫ A'.inv := by
      rw [← Category.assoc (H.map A.inv), hA]
      simp only [Category.id_comp]
    _ = (H.map (homologyMap d n) ≫ (η.app M).inv) ≫ A'.inv :=
      (Category.assoc _ _ _).symm
    _ = ((η.app T).inv ≫
        homologyMap ((H.mapHomologicalComplex (.down ℕ)).map d) n) ≫ A'.inv := by rw [hn]
    _ = (η.app T).inv ≫ homologyMap (t ≫ d') n ≫ A'.inv := by
      rw [hd]
      simp only [Category.assoc]
    _ = _ := by rw [homologyMap_comp]; simp only [Category.assoc]

end CategoryTheory.ProjectiveResolution

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasProjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {E' : Type uE'} [Category.{vE'} E'] [Abelian E']
  (G : C ⥤ E) [G.Additive]
  (H : E ⥤ E') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The canonical composition comparison is natural in a raw reader into
the native selected resolution model. No reader equality is an input. -/
theorem leftDerivedCompIsoOfPreservesHomology_hom_naturality_reader
    (X : C) {T : ChainComplex E ℕ} {T' : ChainComplex E' ℕ}
    (d : T ⟶ (G.mapHomologicalComplex (.down ℕ)).obj (projectiveResolution X).complex)
    (d' : T' ⟶ ((G ⋙ H).mapHomologicalComplex (.down ℕ)).obj (projectiveResolution X).complex)
    (t : (H.mapHomologicalComplex (.down ℕ)).obj T ⟶ T')
    (hd : (H.mapHomologicalComplex (.down ℕ)).map d = t ≫ d') (n : ℕ) :
    H.map (homologyMap d n ≫ ((projectiveResolution X).isoLeftDerivedObj G n).inv) ≫
      (G.leftDerivedCompIsoOfPreservesHomology H n).hom.app X =
        ((mapHomologyFunctorIso n H).app T).inv ≫ homologyMap t n ≫
          homologyMap d' n ≫ ((projectiveResolution X).isoLeftDerivedObj (G ⋙ H) n).inv := by
  let P := projectiveResolution X
  let M := (G.mapHomologicalComplex (.down ℕ)).obj P.complex
  change H.map (homologyMap d n ≫ (P.isoLeftDerivedObj G n).inv) ≫
      (H.map (P.isoLeftDerivedObj G n).hom ≫
        ((mapHomologyFunctorIso n H).app M).inv ≫ (P.isoLeftDerivedObj (G ⋙ H) n).inv) = _
  simpa only [Category.assoc] using P.homologyReader_postcomposition_naturality G H d d' t hd n

end CategoryTheory.Functor
