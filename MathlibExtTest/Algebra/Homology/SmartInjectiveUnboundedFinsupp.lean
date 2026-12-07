/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemSmartKInjectives
public import MathlibExtTest.Algebra.Homology.StrictDerivedHolimFinsupp

/-!
# A genuinely unbounded finite-support system complex and its actual model

Place the original 𝔽₂ finite-support shift system in every integer cochain
degree, with zero differentials. This complex has nonzero cohomology in every
degree and no lower bound. Its actual smart-truncation product-cone replacement
is termwise injective and K-injective, remains unbounded, and has an earned
quasi-isomorphism from this original system complex.

The original degree-zero finite-support phantom embeds into the native holim
of the unbounded complex through an actual cochain retract. The actual model
unit preserves nonvanishing, and its earned strict-limit comparison reads a
nonzero class in strict-limit H¹. All native stage values of that class are
zero by the original stage-map naturality. These are actual unbounded model
values; phantom presence does not deny K-injectivity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace SmartInjectiveUnboundedFinsupp

abbrev k := StrictDerivedHolimFinsupp.k
abbrev Sys := ℕᵒᵖ ⥤ ModuleCat.{0} k
abbrev A := StrictDerivedHolimFinsupp.A

local instance : EnoughInjectives Sys := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : HasDerivedCategory (ModuleCat.{0} k) := HasDerivedCategory.standard
local instance : HasDerivedCategory Sys := HasDerivedCategory.standard

def original : CochainComplex Sys ℤ where
  X _ := A
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

abbrev singleAt (q : ℤ) := (single Sys (ComplexShape.up ℤ) q).obj A

def include (q : ℤ) : singleAt q ⟶ original :=
  mkHomFromSingle (𝟙 A) (fun j _ => by simp [original])
def project (q : ℤ) : original ⟶ singleAt q :=
  mkHomToSingle (𝟙 A) (fun j _ => by simp [original])

theorem include_project (q : ℤ) : include q ≫ project q = 𝟙 (singleAt q) := by
  apply from_single_hom_ext
  simp only [include, project, HomologicalComplex.comp_f, mkHomFromSingle_f, mkHomToSingle_f,
    Category.id_comp, Category.comp_id, Iso.hom_inv_id, HomologicalComplex.id_f]

theorem A_not_isZero : ¬ IsZero A := by
  intro h
  have hz : IsZero (SequentialCoefficient.derivedOne.obj A) := SequentialCoefficient.derivedOne.map_isZero h
  haveI := ModuleCat.subsingleton_of_isZero hz
  exact SequentialDerivedConnectingFinsupp.derivedClass_ne_zero (Subsingleton.elim _ 0)

theorem original_homology_not_isZero (q : ℤ) : ¬ IsZero (original.homology q) := by
  intro h
  have hi : homologyMap (include q) q = 0 := h.eq_of_tgt _ 0
  have hid : 𝟙 ((singleAt q).homology q) = 0 := by
    rw [← homologyMap_id, ← include_project q, homologyMap_comp, hi, CategoryTheory.Limits.zero_comp]
  have hs : IsZero ((singleAt q).homology q) := (IsZero.iff_id_eq_zero _).mpr hid
  exact A_not_isZero ((Iso.isZero_iff (singleObjHomologySelfIso (ComplexShape.up ℤ) q A)).mp hs)

theorem original_not_isStrictlyGE (d : ℤ) : ¬ original.IsStrictlyGE d := by
  intro h
  haveI := h
  exact A_not_isZero (original.isZero_of_isStrictlyGE d (d - 1) (by omega))

def originalClass : (CochainComplex.sequentialHomotopyLimit
    (CochainComplex.InverseSystemInjectiveModels.tower original)).homology 1 :=
  (homologyMap (CochainComplex.sequentialHomotopyLimitMap
    (CochainComplex.InverseSystemInjectiveModels.towerMap (include 0))) 1).hom
      StrictDerivedHolimFinsupp.phantom

theorem originalClass_read :
    (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (CochainComplex.InverseSystemInjectiveModels.towerMap (project 0))) 1).hom originalClass =
        StrictDerivedHolimFinsupp.phantom := by
  have ht : CochainComplex.InverseSystemInjectiveModels.towerMap (include 0) ≫
      CochainComplex.InverseSystemInjectiveModels.towerMap (project 0) = 𝟙 _ := by
    dsimp only [CochainComplex.InverseSystemInjectiveModels.towerMap]
    rw [← Functor.map_comp, include_project, Functor.map_id]
  change (homologyMap (CochainComplex.sequentialHomotopyLimitMap
    (CochainComplex.InverseSystemInjectiveModels.towerMap (include 0))) 1 ≫
      homologyMap (CochainComplex.sequentialHomotopyLimitMap
        (CochainComplex.InverseSystemInjectiveModels.towerMap (project 0))) 1).hom _ = _
  rw [← homologyMap_comp, ← CochainComplex.sequentialHomotopyLimitMap_comp,
    ht, CochainComplex.sequentialHomotopyLimitMap_id, homologyMap_id] <;> rfl

theorem originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  exact StrictDerivedHolimFinsupp.phantom_ne_zero (by rw [← originalClass_read, h, map_zero])

theorem originalClass_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower original) n) 1).hom originalClass = 0 := by
  change (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (CochainComplex.InverseSystemInjectiveModels.towerMap (include 0))) 1 ≫
    homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower original) n) 1).hom _ = 0
  rw [← homologyMap_comp, CochainComplex.SequentialHolimTriangles.stage_naturality,
    homologyMap_comp, ModuleCat.comp_apply, StrictDerivedHolimFinsupp.phantom_stage_zero, map_zero]

abbrev replacement := CochainComplex.InverseSystemSmartKInjectives.replacement k original
abbrev model := replacement.X

local instance : model.IsKInjective := replacement.isKInjective
local instance model_injective (q : ℤ) : Injective (model.X q) := replacement.injective q
local instance : QuasiIso replacement.w := replacement.quasiIso

/-- The actual generated model is also genuinely unbounded. -/
theorem model_not_isStrictlyGE (d : ℤ) : ¬ model.IsStrictlyGE d := by
  intro h
  haveI := h
  have hz : IsZero (model.homology (d - 1)) :=
    (model.sc (d - 1)).isZero_homology_of_isZero_X₂ (model.isZero_of_isStrictlyGE d (d - 1) (by omega))
  exact original_homology_not_isZero (d - 1)
    ((Iso.isZero_iff (asIso (homologyMap replacement.w (d - 1)))).mpr hz)

def modelClass : (CochainComplex.sequentialHomotopyLimit
    (CochainComplex.InverseSystemInjectiveModels.tower model)).homology 1 :=
  (homologyMap (CochainComplex.sequentialHomotopyLimitMap
    (CochainComplex.InverseSystemInjectiveModels.towerMap replacement.w)) 1).hom originalClass

theorem modelClass_ne_zero : modelClass ≠ 0 := by
  haveI := CochainComplex.InverseSystemHolimPlus.systemHolimMap_quasiIso replacement.w
  have hi : Function.Injective (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (CochainComplex.InverseSystemInjectiveModels.towerMap replacement.w)) 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  intro h
  exact originalClass_ne_zero (hi (by simpa only [modelClass, map_zero] using h))

theorem modelClass_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower model) n) 1).hom modelClass = 0 := by
  change (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (CochainComplex.InverseSystemInjectiveModels.towerMap replacement.w)) 1 ≫
    homologyMap (CochainComplex.SequentialHolimTriangles.stage
      (CochainComplex.InverseSystemInjectiveModels.tower model) n) 1).hom _ = 0
  rw [← homologyMap_comp, CochainComplex.SequentialHolimTriangles.stage_naturality,
    homologyMap_comp, ModuleCat.comp_apply, originalClass_stage_zero, map_zero]

def computationIso : (CochainComplex.InverseSystemInjectiveModels.strict model).homology 1 ≅
    (CochainComplex.sequentialHomotopyLimit
      (CochainComplex.InverseSystemInjectiveModels.tower model)).homology 1 := by
  haveI := CochainComplex.InverseSystemInjectiveModels.comparison_quasiIso_of_injective model
  exact asIso (homologyMap (CochainComplex.InverseSystemInjectiveModels.comparison model) 1)

def strictClass : (CochainComplex.InverseSystemInjectiveModels.strict model).homology 1 :=
  computationIso.inv.hom modelClass

theorem strictClass_read : computationIso.hom.hom strictClass = modelClass := ModuleCat.hom_inv_apply _ _

theorem strictClass_ne_zero : strictClass ≠ 0 := by
  intro h
  exact modelClass_ne_zero (by rw [← strictClass_read, h, map_zero])

theorem strictClass_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.InverseSystemInjectiveModels.comparison model ≫
      CochainComplex.SequentialHolimTriangles.stage
        (CochainComplex.InverseSystemInjectiveModels.tower model) n) 1).hom strictClass = 0 := by
  rw [homologyMap_comp, ModuleCat.comp_apply]
  change (homologyMap (CochainComplex.SequentialHolimTriangles.stage
    (CochainComplex.InverseSystemInjectiveModels.tower model) n) 1).hom
      (computationIso.hom.hom strictClass) = 0
  rw [strictClass_read, modelClass_stage_zero]

example : Nonempty ((CochainComplex.InverseSystemUnboundedDerivedHolim.modelLocalizer
    (C := ModuleCat.{0} k)).RightResolution original) :=
  CochainComplex.InverseSystemSmartKInjectives.nonempty_rightResolution k original

end SmartInjectiveUnboundedFinsupp
