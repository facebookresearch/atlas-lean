/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# Induction, cohomology and the actual finite-index counits

The native finite-index induction/coinduction isomorphism followed by native
Shapiro gives the induction cohomology comparison. Its forward map uses the
counit of Res⊣Ind. Corestriction uses the distinct counit of Ind⊣Res. Their
actual coefficient squares follow from the existing induction/coinduction
natural isomorphism and the published Shapiro map equations.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Rep

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]
variable [DecidableRel (QuotientGroup.rightRel S)]

/-- The actual induced representation computes subgroup cohomology through native Shapiro. -/
def inductionIso (A : Rep.{u} k S) (n : ℕ) :
    groupCohomology ((indFunctor k S.subtype).obj A) n ≅ groupCohomology A n := by
  classical
  exact (functor k G n).mapIso (indCoindIso A) ≪≫ coindIso A n

/-- The forward induction comparison is restriction followed by the actual Res⊣Ind counit. -/
lemma inductionIso_hom_eq (A : Rep.{u} k S) (n : ℕ) :
    (inductionIso S A n).hom = map S.subtype ((resIndAdjunction k S).counit.app A) n := by
  classical
  simp only [inductionIso, Iso.trans_hom, Functor.mapIso_hom, functor_map,
    coindIso_hom_eq, resIndAdjunction_counit_app]
  rw [← map_comp]
  simp only [MonoidHom.id_comp]

/-- The actual induction coefficient map agrees with the subgroup coefficient map. -/
@[reassoc]
lemma inductionIso_naturality {A B : Rep.{u} k S} (f : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) ((indFunctor k S.subtype).map f) n ≫ (inductionIso S B n).hom =
      (inductionIso S A n).hom ≫ map (MonoidHom.id S) f n := by
  classical
  have h := congrArg (fun g => (functor k G n).map g) ((indCoindNatIso k S).hom.naturality f)
  simp only [Functor.map_comp] at h
  simp only [inductionIso, Iso.trans_hom, Functor.mapIso_hom]
  change (functor k G n).map ((indFunctor k S.subtype).map f) ≫
      (functor k G n).map (indCoindIso B).hom ≫ (coindIso B n).hom = _
  rw [← Category.assoc, h, Category.assoc, coindIso_hom_naturality]
  simp only [Category.assoc]

/-- Corestriction is the inverse induction comparison followed by the actual Ind⊣Res counit. -/
lemma cor_eq_induction_counit (A : Rep.{u} k G) (n : ℕ) :
    cor S A n = (inductionIso S (res S.subtype A) n).inv ≫
      map (MonoidHom.id G) ((indResAdjunction k S.subtype).counit.app A) n := by
  classical
  simp only [cor, coindResAdjunction_counit_app, inductionIso, Iso.trans_inv,
    Functor.mapIso_inv, functor_map, map_id_comp]
  simp only [Category.assoc]

end groupCohomology
