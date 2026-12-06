/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.Algebra.Homology.Embedding.RestrictionHomotopyCofiberCoefficient
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Coefficient and cofiber comparison at an incoming cut boundary

Restrict the scalar-two rational singleton arrow to nonnegative cochain
degrees and forget its linear structure. The two coefficient/restriction
comparison paths agree, and both retain the actual target coordinate with
rational readout one at degree zero. This degree has no predecessor in
the restricted shape, so no predecessor-dependent arrow comparison is
used.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber

namespace RestrictionHomotopyCofiberCoefficientTests

noncomputable section

private abbrev C := ModuleCat.{0} ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ
private abbrev c := ComplexShape.up ℕ
private abbrev c' := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev K : CochainComplex C ℤ := (HomologicalComplex.single C c' 0).obj V
private abbrev φ : K ⟶ K := (2 : ℤ) • 𝟙 K
private abbrev rφ := HomologicalComplex.restrictionMap φ e
private abbrev F : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat
private abbrev sourceComplex := (F.mapHomologicalComplex c).obj ((homotopyCofiber φ).restriction e)
private abbrev targetComplex := homotopyCofiber ((F.mapHomologicalComplex c).map rφ)

private abbrev pathA : sourceComplex ⟶ targetComplex :=
  (F.mapHomologicalComplex c).map ((restrictionIso φ e).hom) ≫
    (mapHomologicalComplexObjIso rφ F).hom

private abbrev pathB : sourceComplex ⟶ targetComplex :=
  HomologicalComplex.restrictionMap ((mapHomologicalComplexObjIso φ F).hom) e ≫
    (restrictionIso ((F.mapHomologicalComplex c').map φ) e).hom

private def zeroIso : K.X 0 ≅ V := HomologicalComplex.singleObjXSelf c' 0 V

private def sourceUnit : F.obj V ⟶ sourceComplex.X 0 :=
  F.map zeroIso.inv ≫ F.map (inrX φ 0)

private def reader : targetComplex.X 0 ⟶ F.obj V :=
  sndX ((F.mapHomologicalComplex c).map rφ) 0 ≫ F.map zeroIso.hom

private lemma no_predecessor_zero : ¬ ∃ i : ℕ, c.Rel i 0 := by
  rintro ⟨i, hi⟩
  change i + 1 = 0 at hi
  omega

private lemma paths_agree : pathA = pathB :=
  mapHomologicalComplexObjIso_restriction φ F e

private lemma pathA_reader : sourceUnit ≫ pathA.f 0 ≫ reader = 𝟙 (F.obj V) := by
  have hθ : inrX φ 0 ≫ (restrictionIso φ e).hom.f 0 = inrX rφ 0 := by
    simpa only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_inv,
      Category.id_comp] using inrX_restrictionIso_hom_f φ e 0
  change F.map zeroIso.inv ≫ F.map (inrX φ 0) ≫
      F.map ((restrictionIso φ e).hom.f 0) ≫
        (mapHomologicalComplexObjXIso rφ F 0).hom ≫
          sndX ((F.mapHomologicalComplex c).map rφ) 0 ≫ F.map zeroIso.hom =
    𝟙 (F.obj V)
  calc
    _ = F.map zeroIso.inv ≫ F.map (inrX φ 0 ≫ (restrictionIso φ e).hom.f 0) ≫
        (mapHomologicalComplexObjXIso rφ F 0).hom ≫
          sndX ((F.mapHomologicalComplex c).map rφ) 0 ≫ F.map zeroIso.hom := by
      rw [F.map_comp, Category.assoc]
    _ = F.map zeroIso.inv ≫ F.map (inrX rφ 0) ≫
        (mapHomologicalComplexObjXIso rφ F 0).hom ≫
          sndX ((F.mapHomologicalComplex c).map rφ) 0 ≫ F.map zeroIso.hom :=
      congrArg (fun f => F.map zeroIso.inv ≫ F.map f ≫
        (mapHomologicalComplexObjXIso rφ F 0).hom ≫
          sndX ((F.mapHomologicalComplex c).map rφ) 0 ≫ F.map zeroIso.hom) hθ
    _ = F.map zeroIso.inv ≫ F.map zeroIso.hom := by
      simp only [Category.assoc, map_inrX_mapHomologicalComplexObjXIso_hom_assoc,
        inrX_sndX_assoc, Category.id_comp]
    _ = 𝟙 (F.obj V) := by
      rw [← F.map_comp, zeroIso.inv_hom_id, F.map_id]

private lemma pathB_reader : sourceUnit ≫ pathB.f 0 ≫ reader = 𝟙 (F.obj V) := by
  rw [← paths_agree]
  exact pathA_reader

example :
    (¬ ∃ i : ℕ, c.Rel i 0) ∧ pathA = pathB ∧
    (sourceUnit ≫ pathA.f 0 ≫ reader).hom (1 : ℚ) = 1 ∧
    (sourceUnit ≫ pathB.f 0 ≫ reader).hom (1 : ℚ) = 1 := by
  refine ⟨no_predecessor_zero, paths_agree, ?_, ?_⟩
  · rw [pathA_reader]
    rfl
  · rw [pathB_reader]
    rfl

#print axioms HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso_restriction

end

end RestrictionHomotopyCofiberCoefficientTests
