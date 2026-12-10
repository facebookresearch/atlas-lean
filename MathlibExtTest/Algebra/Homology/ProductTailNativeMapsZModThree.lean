/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExtTest.Algebra.Homology.PairInjectiveResolutionZModThree
public import MathlibExt.Algebra.Homology.CochainComplex.PairRightDerivedComparison
public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralSequenceMap
public import MathlibExt.Algebra.Homology.ResolutionProductTailImageMap
public import Mathlib.Algebra.Homology.Single

/-!
# Nonidentity derived and product-tail maps over ZMod 3

The existing three-term complex and its coefficient map given by twice
the identity give a nonidentity ordinary derived map. The new actual
resolution comparison therefore detects a nonidentity homology map of
the original signed complex. The same original coefficient map, placed
in degree zero and sent through the actual pair CE functor, supplies the
native first-page interval and product-total image-filtration squares.
No expected cohomology value or comparison isomorphism is a premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open MathlibExtTest.PairInjectiveResolutionZModThree
open scoped ZeroObject

namespace MathlibExtTest.ProductTailNativeMapsZModThree

abbrev C := CochainComplex (ModuleCat.{0} F) ℕ
abbrev R : ExactInjectiveResolutionFunctor C := pairExactInjectiveResolutionFunctor (k := F)
abbrev Z : C ⥤ ModuleCat.{0} F := zeroCyclesFunctor (R := F)

local instance : HasInjectiveResolutions C := R.hasInjectiveResolutions
local instance : Z.Additive := zeroCyclesFunctor_additive
local instance : PreservesFiniteLimits Z := zeroCyclesFunctor_preservesFiniteLimits

/-- The actual native zeroth cycles of the existing complex are its
original zeroth term, since its original outgoing differential is zero. -/
def zeroCycleTermIso : Z.obj V ≅ V.X 0 where
  hom := V.iCycles 0
  inv := V.liftCycles (𝟙 (V.X 0)) 1 (CochainComplex.next ℕ 0)
    (by rw [V_d_zero_one, comp_zero])
  hom_inv_id := by
    apply (cancel_mono (V.iCycles 0)).mp
    simp only [Category.assoc, HomologicalComplex.liftCycles_i,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by rw [HomologicalComplex.liftCycles_i]

/-- The independent native degree-zero derived comparison retains
the actual original cycles-to-term map. -/
def derivedZeroTermIso : (Z.rightDerived 0).obj V ≅ V.X 0 :=
  Z.rightDerivedZeroIsoSelf.app V ≪≫ zeroCycleTermIso

theorem derivedCoefficient_toTerm :
    (Z.rightDerived 0).map coefficient ≫ derivedZeroTermIso.hom =
      derivedZeroTermIso.hom ≫ coefficient.f 0 := by
  have hcycles : Z.map coefficient ≫ zeroCycleTermIso.hom =
      zeroCycleTermIso.hom ≫ coefficient.f 0 := HomologicalComplex.cyclesMap_i coefficient 0
  change (Z.rightDerived 0).map coefficient ≫
      (Z.rightDerivedZeroIsoSelf.hom.app V ≫ zeroCycleTermIso.hom) =
    (Z.rightDerivedZeroIsoSelf.hom.app V ≫ zeroCycleTermIso.hom) ≫ coefficient.f 0
  rw [← Category.assoc, Z.rightDerivedZeroIsoSelf.hom.naturality coefficient,
    Category.assoc, hcycles, ← Category.assoc]

/-- The original coefficient map has a nonidentity actual derived effect. -/
theorem derivedCoefficient_ne_identity : (Z.rightDerived 0).map coefficient ≠ 𝟙 _ := by
  intro h
  have hn := derivedCoefficient_toTerm
  rw [h, Category.id_comp] at hn
  have ht : coefficient.f 0 = 𝟙 (V.X 0) :=
    (cancel_epi derivedZeroTermIso.hom).mp (by
      simpa only [Category.comp_id] using hn.symm)
  have hv := ConcreteCategory.congr_hom ht (1 : F)
  change coefficient.f 0 (1 : F) = (1 : F) at hv
  rw [coefficient_f_zero_one] at hv
  norm_num at hv

/-- The new actual-resolution comparison detects a nonidentity map
on homology of the original signed complex, without a supplied iso or value. -/
theorem signedHomologyCoefficient_ne_identity :
    homologyMap ((alternatingDifferentialFunctor (R := F)).map coefficient) 0 ≠ 𝟙 _ := by
  intro h
  have hm := pairDerivedZeroCycles_map_eq (k := F) 0 coefficient
  simp only [h, Category.id_comp, Iso.hom_inv_id_app] at hm
  exact derivedCoefficient_ne_identity hm

/-- The same original nonidentity map is placed in one integer cochain degree. -/
def A : CochainComplex C ℤ := (HomologicalComplex.single C (.up ℤ) 0).obj V

def inputMap : A ⟶ A := (HomologicalComplex.single C (.up ℤ) 0).map coefficient

theorem inputMap_ne_identity : inputMap ≠ 𝟙 A := by
  intro h
  have h' : (HomologicalComplex.single C (.up ℤ) 0).map coefficient =
      (HomologicalComplex.single C (.up ℤ) 0).map (𝟙 V) := by
    simpa only [CategoryTheory.Functor.map_id] using h
  exact coefficient_ne_identity ((HomologicalComplex.single C (.up ℤ) 0).map_injective h')

/-- The actual mapped native pair CE bicomplex of that input. -/
def K : HomologicalComplex₂ Ab.{0}ᵒᵖ (.down ℤ) (.down ℤ) :=
  (zeroCyclesAbFunctor (k := F)).op.mapBicomplexInt (R.cartanEilenberg A).bicomplex

instance : K.HasTotal (.down ℤ) := by infer_instance

/-- The original coefficient map supplies an actual native CE bicomplex map. -/
def φ : K ⟶ K :=
  (zeroCyclesAbFunctor (k := F)).op.mapBicomplexIntFunctor.map (R.cartanEilenbergMap inputMap)

theorem firstInterval_square :
    ((HomologicalComplex₂.dualResolutionTailSpectralSequenceHom φ).hom 1 le_rfl).f (0, 0) ≫
        (K.dualResolutionTailSpectralSequenceE1IntervalIso 0 0).hom =
      (K.dualResolutionTailSpectralSequenceE1IntervalIso 0 0).hom ≫
        homologyMap
          ((CategoryTheory.Abelian.SpectralObject.intervalQuotientDiagramMap
            (HomologicalComplex₂.dualResolutionTailEIntHom φ)).app
              (CategoryTheory.ComposableArrows.mk₁
                (homOfLE (show ((-1 : ℤ) : EInt) ≤ ((0 : ℤ) : EInt) by simp)))) 0 :=
  HomologicalComplex₂.dualResolutionTailSpectralSequenceHom_firstInterval φ 0 0

theorem imageFiltration_sameTotal_square :
    HomologicalComplex₂.dualResolutionTailHomologyImageHom φ 0 0 ≫
        (K.dualResolutionTailHomologyImage 0 0).arrow =
      (K.dualResolutionTailHomologyImage 0 0).arrow ≫
        homologyMap (HomologicalComplex₂.dualResolutionTotalHom φ) 0 :=
  HomologicalComplex₂.dualResolutionTailHomologyImageHom_toTotal φ 0 0

end MathlibExtTest.ProductTailNativeMapsZModThree
