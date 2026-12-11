/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.ShortExactTestComplex
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Exactness tested on the actual three-term cochain image

Additive functors carry the three displayed terms and both original maps
to those of the mapped short complex. Outside the three degrees the
native image of the zero object has its canonical zero-object isomorphism.
These charts identify the actual mapped test complex with the test of the
mapped short complex and retain its single-target coefficient map.

The actual image is acyclic exactly when the mapped short complex is
short exact. Consequently exactness of an additive functor is equivalent
to acyclicity of the images of these concrete short-exact three-term tests.
No reflection of zero objects or expected acyclicity certificate is used.
-/

@[expose] public noncomputable section

universe uC vC uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C) (F : C ⥤ D) [F.Additive]

private def imageTestTermIso (i : ℤ) :
    F.obj (S.cochainTestComplex.X i) ≅ (S.map F).cochainTestComplex.X i := by
  by_cases h0 : i = 0
  · subst i
    exact Iso.refl _
  · by_cases h1 : i = 1
    · subst i
      exact Iso.refl _
    · by_cases h2 : i = 2
      · subst i
        exact Iso.refl _
      · change F.obj (S.cochainTestTerm i) ≅ (S.map F).cochainTestTerm i
        simp only [cochainTestTerm, if_neg h0, if_neg h1, if_neg h2]
        exact IsZero.iso (F.map_isZero (isZero_zero C)) (isZero_zero D)

/-- Native degreewise charts identify the actual image of the test with
the test of the actual mapped short complex. -/
def imageCochainTestIso :
    (F.mapHomologicalComplex (.up ℤ)).obj S.cochainTestComplex ≅
      (S.map F).cochainTestComplex :=
  HomologicalComplex.Hom.isoOfComponents (imageTestTermIso S F) (fun i j hij => by
    obtain rfl : i + 1 = j := hij
    by_cases h0 : i = 0
    · subst i
      change (𝟙 _) ≫ F.map S.f = F.map S.f ≫ (𝟙 _)
      simp only [Category.id_comp, Category.comp_id]
    · by_cases h1 : i = 1
      · subst i
        change (𝟙 _) ≫ F.map S.g = F.map S.g ≫ (𝟙 _)
        simp only [Category.id_comp, Category.comp_id]
      · change (imageTestTermIso S F i).hom ≫ (S.map F).cochainTestComplex.d i (i + 1) =
          F.map (S.cochainTestComplex.d i (i + 1)) ≫ (imageTestTermIso S F (i + 1)).hom
        rw [(S.map F).cochainTestComplex_d_other i h0 h1, S.cochainTestComplex_d_other i h0 h1,
          F.map_zero, comp_zero, zero_comp])

/-- The actual mapped test is acyclic precisely when its mapped short
complex is short exact, by the native homology charts of the same complex iso. -/
theorem imageCochainTest_acyclic_iff :
    ((F.mapHomologicalComplex (.up ℤ)).obj S.cochainTestComplex).Acyclic ↔ (S.map F).ShortExact := by
  rw [← (S.map F).cochainTestComplex_acyclic_iff]
  let e := S.imageCochainTestIso F
  constructor
  · intro h i
    apply ((S.map F).cochainTestComplex.exactAt_iff_isZero_homology i).mpr
    exact ((((F.mapHomologicalComplex (.up ℤ)).obj S.cochainTestComplex).
      exactAt_iff_isZero_homology i).mp (h i)).of_iso
      ((homologyFunctor D (.up ℤ) i).mapIso e).symm
  · intro h i
    apply (((F.mapHomologicalComplex (.up ℤ)).obj S.cochainTestComplex).
      exactAt_iff_isZero_homology i).mpr
    exact (((S.map F).cochainTestComplex.exactAt_iff_isZero_homology i).mp (h i)).of_iso
      ((homologyFunctor D (.up ℤ) i).mapIso e)

/-- The actual image chart retains the original single-target coefficient
map and the native single/functor comparison. -/
@[reassoc]
theorem imageCochainTestIso_singleMap {I : C} (g : S.X₁ ⟶ I) :
    (F.mapHomologicalComplex (.up ℤ)).map (S.cochainTestToSingle g) ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app I =
      (S.imageCochainTestIso F).hom ≫ (S.map F).cochainTestToSingle (F.map g) := by
  ext i
  by_cases hi : i = 0
  · subst i
    apply (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F.obj I)).hom).mp
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, ← F.map_comp, S.cochainTestToSingle_f_zero,
      Category.assoc, (S.map F).cochainTestToSingle_f_zero]
    change F.map g = (𝟙 _) ≫ F.map g
    exact (Category.id_comp _).symm
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (F.obj I) i hi).eq_of_tgt _ _

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- Exactness of the additive functor is tested by the actual images of
short-exact three-term integer complexes, with both original maps retained. -/
theorem exact_iff_acyclic_shortExact_tests :
    (PreservesFiniteLimits F ∧ PreservesFiniteColimits F) ↔
      ∀ (S : ShortComplex C), S.ShortExact →
        ((F.mapHomologicalComplex (.up ℤ)).obj S.cochainTestComplex).Acyclic := by
  constructor
  · rintro ⟨hL, hC⟩ S hS
    letI := hL
    letI := hC
    exact (S.imageCochainTest_acyclic_iff F).mpr (hS.map_of_exact F)
  · intro h
    apply ((Functor.exact_tfae F).out 0 3).mp
    intro S hS
    exact (S.imageCochainTest_acyclic_iff F).mp (h S hS)

end CategoryTheory.Functor
