/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemUnboundedDerivedHolim
public import MathlibExtTest.Algebra.Homology.StrictDerivedHolimFinsupp

/-!
# A genuine K-injective strict-limit model of the finite-support phantom

The coefficient world is ModuleCat over 𝔽₂. The original finite-support
system complex is replaced by its actual native bounded injective right
resolution. This supplies a literal termwise injective K-injective complex
of inverse systems and an actual quasi-isomorphism from the original complex.

The existing nonzero phantom maps to a nonzero native holim class of the model.
The model's earned strict-limit comparison reads that same class in strict
limit H¹. Every native stage H¹ remains zero by actual pointwise
quasi-isomorphisms. Thus a genuine K-injective system model computes a nonzero
stage-invisible strict-limit cohomology class. K-injectivity concerns the
system complex and does not assert that the derived limit of its H⁰ tower is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace KInjectiveStrictLimitFinsupp

abbrev k := StrictDerivedHolimFinsupp.k
abbrev Sys := ℕᵒᵖ ⥤ ModuleCat.{0} k

local instance : EnoughInjectives Sys := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : HasDerivedCategory (ModuleCat.{0} k) := HasDerivedCategory.standard
local instance : HasDerivedCategory Sys := HasDerivedCategory.standard

abbrev original := StrictDerivedHolimFinsupp.bounded StrictDerivedHolimFinsupp.A
abbrev replacement := CochainComplex.InverseSystemKInjectiveReplacement.ofBounded original
abbrev model := replacement.X

local instance model_injective (i : ℤ) : Injective (model.X i) := replacement.injective i
local instance : model.IsKInjective := replacement.isKInjective
local instance : QuasiIso replacement.w := replacement.quasiIso

/-- This unit is the actual native injective right-resolution map. -/
theorem replacement_unit : replacement.w =
    (CochainComplex.InverseSystemAcyclicComputations.toModel original).hom := rfl

/-- The native model has system K-injectivity earned from its actual lower bound. -/
theorem model_isKInjective : model.IsKInjective := inferInstance

def computationIso : (CochainComplex.InverseSystemInjectiveModels.strict model).homology 1 ≅
    (CochainComplex.sequentialHomotopyLimit (CochainComplex.InverseSystemInjectiveModels.tower model)).homology 1 := by
  haveI := CochainComplex.InverseSystemInjectiveModels.comparison_quasiIso_of_injective model
  exact asIso (homologyMap (CochainComplex.InverseSystemInjectiveModels.comparison model) 1)

/-- The original nonzero class under the actual native holim map of the replacement unit. -/
def holimClass : (CochainComplex.sequentialHomotopyLimit
    (CochainComplex.InverseSystemInjectiveModels.tower model)).homology 1 :=
  (homologyMap (CochainComplex.sequentialHomotopyLimitMap
    (CochainComplex.InverseSystemInjectiveModels.towerMap replacement.w)) 1).hom
      StrictDerivedHolimFinsupp.phantom

theorem holimClass_ne_zero : holimClass ≠ 0 := by
  haveI := CochainComplex.InverseSystemHolimPlus.systemHolimMap_quasiIso replacement.w
  have hi : Function.Injective (homologyMap (CochainComplex.sequentialHomotopyLimitMap
      (CochainComplex.InverseSystemInjectiveModels.towerMap replacement.w)) 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  intro h
  exact StrictDerivedHolimFinsupp.phantom_ne_zero (hi (by simpa only [holimClass, map_zero] using h))

/-- The actual strict-limit model computes this same native holim phantom. -/
def strictClass : (CochainComplex.InverseSystemInjectiveModels.strict model).homology 1 :=
  computationIso.inv.hom holimClass

theorem strictClass_read : computationIso.hom.hom strictClass = holimClass :=
  ModuleCat.hom_inv_apply _ _

theorem strictClass_ne_zero : strictClass ≠ 0 := by
  intro h
  exact holimClass_ne_zero (by rw [← strictClass_read, h, map_zero])

/-- Actual pointwise quasi-isomorphisms keep every model stage H¹ zero. -/
theorem model_stage_homology_one_isZero (n : ℕ) :
    IsZero (((CochainComplex.InverseSystemInjectiveModels.tower model).obj (op n)).homology 1) := by
  have hs := isZero_single_obj_homology (ComplexShape.up ℤ) 0
    (StrictDerivedHolimFinsupp.A.obj (op n)) 1 (by decide)
  have ho : IsZero (((CochainComplex.InverseSystemInjectiveModels.tower original.obj).obj (op n)).homology 1) :=
    (Iso.isZero_iff ((homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℤ) 1).mapIso
      ((StrictDerivedHolimFinsupp.towerIso StrictDerivedHolimFinsupp.A).app (op n)))).mpr hs
  haveI := CochainComplex.InverseSystemHolimPlus.towerMap_quasiIso replacement.w (op n)
  exact (Iso.isZero_iff (asIso (homologyMap
    ((CochainComplex.InverseSystemInjectiveModels.towerMap replacement.w).app (op n)) 1))).mp ho

/-- This nonzero strict-limit class is invisible under all actual native stage maps. -/
theorem strictClass_stage_zero (n : ℕ) :
    (homologyMap (CochainComplex.InverseSystemInjectiveModels.comparison model ≫
      CochainComplex.SequentialHolimTriangles.stage
        (CochainComplex.InverseSystemInjectiveModels.tower model) n) 1).hom strictClass = 0 := by
  have hm : homologyMap (CochainComplex.InverseSystemInjectiveModels.comparison model ≫
      CochainComplex.SequentialHolimTriangles.stage
        (CochainComplex.InverseSystemInjectiveModels.tower model) n) 1 = 0 :=
    (model_stage_homology_one_isZero n).eq_of_tgt _ 0
  rw [hm]
  rfl

/-- The full native holim unit computes this actual K-injective system model. -/
theorem model_full_unit_isIso :
    IsIso ((CochainComplex.InverseSystemUnboundedDerivedHolim.holimUnit (C := ModuleCat.{0} k)).app model) :=
  (CochainComplex.InverseSystemUnboundedDerivedHolim.holimUnit_isIso_iff_comparison model).mpr
    (CochainComplex.InverseSystemInjectiveModels.comparison_quasiIso_of_injective model)

/-- The original degree-zero system still fails that actual full unit computation. -/
theorem original_full_unit_not_isIso :
    ¬ IsIso ((CochainComplex.InverseSystemUnboundedDerivedHolim.holimUnit (C := ModuleCat.{0} k)).app original.obj) := by
  intro h
  exact StrictDerivedHolimFinsupp.comparison_not_quasiIso
    ((CochainComplex.InverseSystemUnboundedDerivedHolim.holimUnit_isIso_iff_comparison original.obj).mp h)

end KInjectiveStrictLimitFinsupp
