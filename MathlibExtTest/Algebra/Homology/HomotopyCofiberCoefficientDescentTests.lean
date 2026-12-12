/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.Algebra.Homology.HomotopyCofiberCoefficientDescent
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
meta import Mathlib.Tactic.NormNum

/-!
# A mapped nonzero null-homotopy

The rational singleton arrow is twice the identity. Its canonical
null-homotopy after the target inclusion into the cofiber has a nonzero
shifted-source component. Forgetting the linear structure maps this
actual component to a nonzero homomorphism of abelian groups with
rational readout one. The corresponding mapped descendant composes
with the native coefficient comparison to give the identity.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber

namespace HomotopyCofiberCoefficientDescentTests

noncomputable section

private abbrev C := ModuleCat.{0} ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ
private abbrev c := ComplexShape.up ℤ
private abbrev K : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj V
private abbrev φ : K ⟶ K := (2 : ℤ) • 𝟙 K
private abbrev T := homotopyCofiber φ
private abbrev α : K ⟶ T := inr φ
private abbrev F : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat

private def predecessor : ∀ j : ℤ, ∃ i, c.Rel i j :=
  fun j => ⟨j - 1, by simp⟩

private abbrev h : _root_.Homotopy (φ ≫ α) 0 :=
  inrCompHomotopy φ predecessor

private abbrev hF : _root_.Homotopy
    ((F.mapHomologicalComplex c).map φ ≫ (F.mapHomologicalComplex c).map α) 0 :=
  mappedNullHomotopy φ F α h

private def zeroIso : K.X 0 ≅ V := HomologicalComplex.singleObjXSelf c 0 V

private lemma edge : c.Rel (-1) 0 := by
  change (-1 : ℤ) + 1 = 0
  norm_num

private def reader : T.X (-1) ⟶ V := fstX φ (-1) 0 edge ≫ zeroIso.hom

private lemma original_hom_reader :
    zeroIso.inv ≫ h.hom 0 (-1) ≫ reader = 𝟙 V := by
  change zeroIso.inv ≫ (inrCompHomotopy φ predecessor).hom 0 (-1) ≫
      fstX φ (-1) 0 edge ≫ zeroIso.hom = 𝟙 V
  rw [inrCompHomotopy_hom φ predecessor 0 (-1) edge]
  simp only [inlX_fstX_assoc, Iso.inv_hom_id]

private lemma mapped_hom_reader :
    F.map zeroIso.inv ≫ hF.hom 0 (-1) ≫ F.map reader = 𝟙 (F.obj V) := by
  change F.map zeroIso.inv ≫ (mappedNullHomotopy φ F α h).hom 0 (-1) ≫
      F.map reader = 𝟙 (F.obj V)
  rw [mappedNullHomotopy_hom]
  simpa only [F.map_comp, F.map_id] using
    congrArg (fun f : V ⟶ V => F.map f) original_hom_reader

private lemma mapped_hom_nonzero : hF.hom 0 (-1) ≠ 0 := by
  intro hz
  have he := mapped_hom_reader
  rw [hz, zero_comp, comp_zero] at he
  have h1 := ConcreteCategory.congr_hom he (1 : ℚ)
  change (0 : ℚ) = 1 at h1
  norm_num at h1

private lemma original_desc_identity : desc φ α h = 𝟙 T := by
  apply HomologicalComplex.hom_ext
  intro i
  have hi : c.Rel i (i + 1) := by
    change i + 1 = i + 1
    rfl
  apply ext_from_X φ (i + 1) i hi
  · simpa only [h, inrCompHomotopy_hom, id_f, Category.comp_id] using
      inlX_desc_f φ α h (i + 1) i hi
  · simpa only [α, inr_f, id_f, Category.comp_id] using inrX_desc_f φ α h i

example :
    (F.map zeroIso.inv ≫ hF.hom 0 (-1) ≫ F.map reader).hom (1 : ℚ) = (1 : ℚ) ∧
    hF.hom 0 (-1) ≠ 0 ∧
    (mapHomologicalComplexObjIso φ F).hom ≫
        desc ((F.mapHomologicalComplex c).map φ)
          ((F.mapHomologicalComplex c).map α) hF =
      𝟙 ((F.mapHomologicalComplex c).obj T) := by
  refine ⟨?_, mapped_hom_nonzero, ?_⟩
  · rw [mapped_hom_reader]
    exact AddCommGrpCat.id_apply (F.obj V) (1 : ℚ)
  · change (mapHomologicalComplexObjIso φ F).hom ≫
        desc ((F.mapHomologicalComplex c).map φ)
          ((F.mapHomologicalComplex c).map α) (mappedNullHomotopy φ F α h) =
      𝟙 ((F.mapHomologicalComplex c).obj T)
    rw [mapHomologicalComplexObjIso_hom_desc, original_desc_identity,
      (F.mapHomologicalComplex c).map_id]

#print axioms HomologicalComplex.homotopyCofiber.mappedNullHomotopy_hom
#print axioms HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso_hom_desc
#print axioms HomologicalComplex.homotopyCofiber.mappedNullHomotopy_desc_coefficient_naturality

end

end HomotopyCofiberCoefficientDescentTests
