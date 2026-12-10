/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.QuasiIsoProjectiveComparison

/-!
# Native Ext and projective comparison naturality

Actual object squares give source and target naturality of native graded
Ext isomorphism transport. Arbitrary actual resolution maps correspond to
native degree-zero precomposition and postcomposition. Combining these
proved comparisons gives naturality of the actual quasi-isomorphism
resolution transport, without an assumed square of inverse comparison maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CochainComplex HomComplex Abelian

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' Z Z' : C}

private theorem inverse_source_square (e : X ≅ X') (f : Y ≅ Y')
    (a : X ⟶ Y) (a' : X' ⟶ Y') (h : e.hom ≫ a' = a ≫ f.hom) :
    e.inv ≫ a = a' ≫ f.inv := by
  calc
    e.inv ≫ a = e.inv ≫ (a ≫ f.hom) ≫ f.inv := by
      simp only [Category.assoc, f.hom_inv_id, Category.comp_id]
    _ = e.inv ≫ (e.hom ≫ a') ≫ f.inv := by rw [h]
    _ = a' ≫ f.inv := by
      simp only [← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- An actual source square gives native homogeneous Ext naturality. -/
theorem iso_source_square (e : X ≅ X') (f : Y ≅ Y')
    (a : X ⟶ Y) (a' : X' ⟶ Y') (h : e.hom ≫ a' = a ≫ f.hom)
    {n : ℕ} (x : Ext.{w} Y Z n) :
    (mk₀ e.inv).comp ((mk₀ a).comp x (zero_add n)) (zero_add n) =
      (mk₀ a').comp ((mk₀ f.inv).comp x (zero_add n)) (zero_add n) := by
  rw [← comp_assoc_of_second_deg_zero, ← comp_assoc_of_second_deg_zero,
    mk₀_comp_mk₀, mk₀_comp_mk₀, inverse_source_square e f a a' h]

/-- The actual source square remains natural after native total Ext target transport. -/
theorem gradedHomIso_source_square (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z')
    (a : X ⟶ Y) (a' : X' ⟶ Y') (h : e.hom ≫ a' = a ≫ f.hom) (x : Total Y Z) :
    gradedHomIso e g (totalPrecomp a x) = totalPrecomp a' (gradedHomIso f g x) := by
  simp only [gradedHomIso_apply]
  rw [totalPrecomp_postcomp, totalPrecomp_comp, totalPrecomp_comp,
    inverse_source_square e f a a' h]

/-- Actual coefficient squares give native total Ext naturality. -/
theorem gradedHomIso_target_square (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z')
    (a : Y ⟶ Z) (a' : Y' ⟶ Z') (h : f.hom ≫ a' = a ≫ g.hom) (x : Total X Y) :
    gradedHomIso e g (totalPostcomp a x) = totalPostcomp a' (gradedHomIso e f x) := by
  simp only [gradedHomIso_apply]
  rw [totalPrecomp_postcomp, totalPostcomp_comp, totalPostcomp_comp, h]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' Z Z' : C} {P : ProjectiveResolution X} {P' : ProjectiveResolution X'}
  {Q : ProjectiveResolution Y} {Q' : ProjectiveResolution Y'}
  {S : ProjectiveResolution Z} {S' : ProjectiveResolution Z'}

/-- Every actual source-resolution map gives the native total Ext source map. -/
theorem gradedHomEquiv_precomp_comparison (a : X ⟶ Y) (d : Hom P Q a)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      Q.cochainComplex S.cochainComplex) :
    P.gradedHomEquiv S (CohomologyClass.totalPrecomp Int.ofNatHom.toAddMonoidHom d.hom' x) =
      Ext.totalPrecomp a (Q.gradedHomEquiv S x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n x =>
    rw [CohomologyClass.totalPrecomp_include, gradedHomEquiv_include,
      gradedClassEquiv_precomp, gradedHomEquiv_include, Ext.totalPrecomp_include]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Every actual target-resolution map gives the native total Ext coefficient map. -/
theorem gradedHomEquiv_postcomp_comparison (a : Y ⟶ Z) (d : Hom Q S a)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      P.cochainComplex Q.cochainComplex) :
    P.gradedHomEquiv S (CohomologyClass.totalPostcomp Int.ofNatHom.toAddMonoidHom d.hom' x) =
      Ext.totalPostcomp a (P.gradedHomEquiv Q x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n x =>
    rw [CohomologyClass.totalPostcomp_include, gradedHomEquiv_include,
      gradedClassEquiv_postcomp, gradedHomEquiv_include, Ext.totalPostcomp_include]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Actual object source squares earn naturality for all supplied resolution comparison maps. -/
theorem quasiIsoTransport_source_square (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z')
    (a : X ⟶ Y) (a' : X' ⟶ Y') (h : e.hom ≫ a' = a ≫ f.hom)
    (p : Hom P P' e.hom) (q : Hom Q Q' f.hom) (s : Hom S S' g.hom)
    (d : Hom P Q a) (d' : Hom P' Q' a')
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      Q.cochainComplex S.cochainComplex) :
    CohomologyClass.gradedCoefficientEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom p.hom' s.hom'
        (CohomologyClass.totalPrecomp Int.ofNatHom.toAddMonoidHom d.hom' x) =
      CohomologyClass.totalPrecomp Int.ofNatHom.toAddMonoidHom d'.hom'
        (CohomologyClass.gradedCoefficientEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom
          q.hom' s.hom' x) := by
  apply (P'.gradedHomEquiv S').injective
  rw [gradedHomEquiv_quasiIso_transport, gradedHomEquiv_precomp_comparison,
    gradedHomEquiv_precomp_comparison, gradedHomEquiv_quasiIso_transport]
  exact Ext.gradedHomIso_source_square e f g a a' h _

/-- Actual coefficient squares earn naturality without a chosen comparison-square oracle. -/
theorem quasiIsoTransport_target_square (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z')
    (a : Y ⟶ Z) (a' : Y' ⟶ Z') (h : f.hom ≫ a' = a ≫ g.hom)
    (p : Hom P P' e.hom) (q : Hom Q Q' f.hom) (s : Hom S S' g.hom)
    (d : Hom Q S a) (d' : Hom Q' S' a')
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      P.cochainComplex Q.cochainComplex) :
    CohomologyClass.gradedCoefficientEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom p.hom' s.hom'
        (CohomologyClass.totalPostcomp Int.ofNatHom.toAddMonoidHom d.hom' x) =
      CohomologyClass.totalPostcomp Int.ofNatHom.toAddMonoidHom d'.hom'
        (CohomologyClass.gradedCoefficientEquivOfQuasiIso Int.ofNatHom.toAddMonoidHom
          p.hom' q.hom' x) := by
  apply (P'.gradedHomEquiv S').injective
  rw [gradedHomEquiv_quasiIso_transport, gradedHomEquiv_postcomp_comparison,
    gradedHomEquiv_postcomp_comparison, gradedHomEquiv_quasiIso_transport]
  exact Ext.gradedHomIso_target_square e f g a a' h _

end CategoryTheory.ProjectiveResolution
