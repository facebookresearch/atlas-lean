/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomotopyCofiber
public import MathlibExt.Algebra.Homology.HomotopyCofiberCoefficientNaturality

/-!
# Coefficient compatibility of restricted homotopy cofibers

For an outgoing-closed embedding, restricting a homotopy cofiber and
applying an additive coefficient functor give the same comparison with
the cofiber of the restricted mapped arrow. The two paths use the
existing restriction and coefficient comparisons.

No predecessor condition is required. In particular, the square applies
at an incoming boundary of the restricted shape. Outgoing closure ensures
that every ambient shifted-source coordinate at a retained degree is
also retained by the restriction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' uC vC uD vD

namespace HomologicalComplex.homotopyCofiber

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  {K L : HomologicalComplex C c'} (φ : K ⟶ L)
  (F : C ⥤ D) [F.Additive] (e : c.Embedding c') [e.IsTruncGE]

/-- The coefficient comparison commutes with the homotopy-cofiber comparison
for an outgoing-closed restriction, including incoming boundary degrees. -/
@[reassoc]
theorem mapHomologicalComplexObjIso_restriction :
    (F.mapHomologicalComplex c).map ((restrictionIso φ e).hom) ≫
        (mapHomologicalComplexObjIso (HomologicalComplex.restrictionMap φ e) F).hom =
      HomologicalComplex.restrictionMap ((mapHomologicalComplexObjIso φ F).hom) e ≫
        (restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom := by
  ext i
  change F.map ((restrictionIso φ e).hom.f i) ≫
      (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom =
    (mapHomologicalComplexObjXIso φ F (e.f i)).hom ≫
      (restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom.f i
  apply mapped_ext_from_X φ F (e.f i)
  · intro j hij
    obtain ⟨k, rfl⟩ := e.mem_next hij
    have hik : c.Rel i k := (e.rel_iff i k).mp hij
    have hθ : inlX φ (e.f k) (e.f i) (e.rel hik) ≫
        (restrictionIso φ e).hom.f i =
      inlX (HomologicalComplex.restrictionMap φ e) k i hik := by
      have h := inlX_restrictionIso_hom_f φ e k i hik
      simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_inv] at h
      exact (congrArg (fun f => inlX φ (e.f k) (e.f i) (e.rel hik) ≫ f)
        (Category.id_comp ((restrictionIso φ e).hom.f i))).symm.trans
          (h.trans (Category.id_comp _))
    have hθF : inlX ((F.mapHomologicalComplex c').map φ)
        (e.f k) (e.f i) (e.rel hik) ≫
          (restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom.f i =
      inlX (HomologicalComplex.restrictionMap ((F.mapHomologicalComplex c').map φ) e)
        k i hik := by
      have h := inlX_restrictionIso_hom_f ((F.mapHomologicalComplex c').map φ) e k i hik
      simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_inv] at h
      exact (congrArg (fun f => inlX ((F.mapHomologicalComplex c').map φ)
        (e.f k) (e.f i) (e.rel hik) ≫ f)
        (Category.id_comp ((restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom.f i))).
          symm.trans (h.trans (Category.id_comp _))
    change F.map (inlX φ (e.f k) (e.f i) (e.rel hik)) ≫
        F.map ((restrictionIso φ e).hom.f i) ≫
          (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom =
      F.map (inlX φ (e.f k) (e.f i) (e.rel hik)) ≫
        (mapHomologicalComplexObjXIso φ F (e.f i)).hom ≫
          (restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom.f i
    calc
      _ = F.map (inlX φ (e.f k) (e.f i) (e.rel hik) ≫
          (restrictionIso φ e).hom.f i) ≫
            (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom := by
        rw [F.map_comp, Category.assoc]
      _ = F.map (inlX (HomologicalComplex.restrictionMap φ e) k i hik) ≫
          (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom :=
        congrArg (fun f => F.map f ≫
          (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom) hθ
      _ = inlX ((F.mapHomologicalComplex c).map (HomologicalComplex.restrictionMap φ e))
          k i hik :=
        map_inlX_mapHomologicalComplexObjXIso_hom
          (HomologicalComplex.restrictionMap φ e) F k i hik
      _ = _ := by
        rw [map_inlX_mapHomologicalComplexObjXIso_hom_assoc]
        exact hθF.symm
  · have hθ : inrX φ (e.f i) ≫ (restrictionIso φ e).hom.f i =
        inrX (HomologicalComplex.restrictionMap φ e) i := by
      have h := inrX_restrictionIso_hom_f φ e i
      simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_inv] at h
      exact (congrArg (fun f => inrX φ (e.f i) ≫ f)
        (Category.id_comp ((restrictionIso φ e).hom.f i))).symm.trans
          (h.trans (Category.id_comp _))
    have hθF : inrX ((F.mapHomologicalComplex c').map φ) (e.f i) ≫
        (restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom.f i =
      inrX (HomologicalComplex.restrictionMap ((F.mapHomologicalComplex c').map φ) e) i := by
      have h := inrX_restrictionIso_hom_f ((F.mapHomologicalComplex c').map φ) e i
      simp only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_inv] at h
      exact (congrArg (fun f => inrX ((F.mapHomologicalComplex c').map φ) (e.f i) ≫ f)
        (Category.id_comp ((restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom.f i))).
          symm.trans (h.trans (Category.id_comp _))
    change F.map (inrX φ (e.f i)) ≫ F.map ((restrictionIso φ e).hom.f i) ≫
        (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom =
      F.map (inrX φ (e.f i)) ≫ (mapHomologicalComplexObjXIso φ F (e.f i)).hom ≫
        (restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom.f i
    calc
      _ = F.map (inrX φ (e.f i) ≫ (restrictionIso φ e).hom.f i) ≫
          (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom := by
        rw [F.map_comp, Category.assoc]
      _ = F.map (inrX (HomologicalComplex.restrictionMap φ e) i) ≫
          (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom :=
        congrArg (fun f => F.map f ≫
          (mapHomologicalComplexObjXIso (HomologicalComplex.restrictionMap φ e) F i).hom) hθ
      _ = inrX ((F.mapHomologicalComplex c).map (HomologicalComplex.restrictionMap φ e)) i :=
        map_inrX_mapHomologicalComplexObjXIso_hom (HomologicalComplex.restrictionMap φ e) F i
      _ = _ := by
        rw [map_inrX_mapHomologicalComplexObjXIso_hom_assoc]
        exact hθF.symm

end HomologicalComplex.homotopyCofiber
