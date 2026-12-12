/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.Algebra.Homology.Embedding.ExtendFunctorMapCoordinates
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
meta import Mathlib.Tactic.NormNum

/-!
# Nonzero retained coordinates of coefficient extension

Extend the integer singleton to integer cochain degrees and forget its
module structure. A unit at the retained degree zero has readout one
through both the forward and inverse coefficient/extension comparisons.
Thus the retained comparison is exercised on actual nonzero coordinates.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ExtendFunctorMapCoordinatesTests

noncomputable section

private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.down ℕ
private abbrev c' := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingDownNat
private abbrev K : ChainComplex C ℕ := (HomologicalComplex.single C c 0).obj V
private abbrev F : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat
private abbrev θ := (F.mapHomologicalComplexExtendIso e).app K

private def zeroIso : K.X 0 ≅ V := HomologicalComplex.singleObjXSelf c 0 V
private def sourceCoordinate := ((F.mapHomologicalComplex c).obj K).extendXIso e
  (show e.f 0 = (0 : ℤ) by rfl)
private def originalCoordinate := K.extendXIso e (show e.f 0 = (0 : ℤ) by rfl)

private def forwardUnit : F.obj V ⟶ (((F.mapHomologicalComplex c).obj K).extend e).X 0 :=
  F.map zeroIso.inv ≫ sourceCoordinate.inv

private def forwardReader : ((F.mapHomologicalComplex c').obj (K.extend e)).X 0 ⟶ F.obj V :=
  F.map originalCoordinate.hom ≫ F.map zeroIso.hom

private def inverseUnit : F.obj V ⟶ ((F.mapHomologicalComplex c').obj (K.extend e)).X 0 :=
  F.map zeroIso.inv ≫ F.map originalCoordinate.inv

private def inverseReader : (((F.mapHomologicalComplex c).obj K).extend e).X 0 ⟶ F.obj V :=
  sourceCoordinate.hom ≫ F.map zeroIso.hom

private lemma forward_readout : forwardUnit ≫ θ.hom.f 0 ≫ forwardReader = 𝟙 (F.obj V) := by
  have hθ : θ.hom.f 0 ≫ F.map originalCoordinate.hom = sourceCoordinate.hom :=
    F.mapHomologicalComplexExtendIso_hom_app_f e K 0 0 (show e.f 0 = (0 : ℤ) by rfl)
  change F.map zeroIso.inv ≫ sourceCoordinate.inv ≫ θ.hom.f 0 ≫
      F.map originalCoordinate.hom ≫ F.map zeroIso.hom = 𝟙 (F.obj V)
  calc
    _ = F.map zeroIso.inv ≫ sourceCoordinate.inv ≫ sourceCoordinate.hom ≫
        F.map zeroIso.hom := by
      simpa only [Category.assoc] using
        congrArg (fun f => F.map zeroIso.inv ≫ sourceCoordinate.inv ≫ f ≫
          F.map zeroIso.hom) hθ
    _ = F.map zeroIso.inv ≫ F.map zeroIso.hom := by
      simp only [Iso.inv_hom_id_assoc]
    _ = 𝟙 (F.obj V) := by
      rw [← F.map_comp, zeroIso.inv_hom_id, F.map_id]

private lemma inverse_readout : inverseUnit ≫ θ.inv.f 0 ≫ inverseReader = 𝟙 (F.obj V) := by
  have hθ : F.map originalCoordinate.inv ≫ θ.inv.f 0 = sourceCoordinate.inv :=
    F.map_extendXIso_inv_mapHomologicalComplexExtendIso_inv_app_f e K (show e.f 0 = (0 : ℤ) by rfl)
  change F.map zeroIso.inv ≫ F.map originalCoordinate.inv ≫ θ.inv.f 0 ≫
      sourceCoordinate.hom ≫ F.map zeroIso.hom = 𝟙 (F.obj V)
  calc
    _ = F.map zeroIso.inv ≫ sourceCoordinate.inv ≫ sourceCoordinate.hom ≫
        F.map zeroIso.hom := by
      simpa only [Category.assoc] using
        congrArg (fun f => F.map zeroIso.inv ≫ f ≫ sourceCoordinate.hom ≫
          F.map zeroIso.hom) hθ
    _ = F.map zeroIso.inv ≫ F.map zeroIso.hom := by
      simp only [Iso.inv_hom_id_assoc]
    _ = 𝟙 (F.obj V) := by
      rw [← F.map_comp, zeroIso.inv_hom_id, F.map_id]

private lemma forwardUnit_nonzero : forwardUnit ≠ 0 := by
  intro hz
  have he := forward_readout
  rw [hz, zero_comp] at he
  have h1 := ConcreteCategory.congr_hom he (1 : ℤ)
  change (0 : ℤ) = 1 at h1
  norm_num at h1

example :
    (forwardUnit ≫ θ.hom.f 0 ≫ forwardReader).hom (1 : ℤ) = 1 ∧
    (inverseUnit ≫ θ.inv.f 0 ≫ inverseReader).hom (1 : ℤ) = 1 ∧
    forwardUnit ≠ 0 := by
  refine ⟨?_, ?_, forwardUnit_nonzero⟩
  · rw [forward_readout]
    rfl
  · rw [inverse_readout]
    rfl

#print axioms CategoryTheory.Functor.mapHomologicalComplexExtendIso_hom_app_f
#print axioms CategoryTheory.Functor.mapHomologicalComplexExtendIso_inv_app_f
#print axioms CategoryTheory.Functor.map_extendXIso_inv_mapHomologicalComplexExtendIso_inv_app_f

end

end ExtendFunctorMapCoordinatesTests
