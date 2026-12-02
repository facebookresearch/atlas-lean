/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.LeftDerived.BifunctorBalance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Tactic.NormNum

/-!
# Rational tensor balance and augmentation coordinates

The bifunctor is tensor product of rational vector spaces, covariant in both variables.
Freeness over the field gives flatness; the native flat-tensor exactness lemmas earn both
homology-preservation premises of `balanceIso`. The raw tensor `1 ⊗ 2` defines a nonzero
degree-zero derived class independently of balance. Multiplication by three in the second
variable changes its coordinate from two to six, and the actual balance map respects that map.
Both degree-one augmentation restrictions preserve independently formed nonzero tensors.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LeftDerivedBalance
open scoped TensorProduct

namespace HorseshoeCartanReviewClients.TensorBalanceField

private abbrev MC := ModuleCat.{0} ℚ
private abbrev V : MC := ModuleCat.of ℚ ℚ
private abbrev F : MC ⥤ MC ⥤ MC := curriedTensor MC
private abbrev c := ComplexShape.down ℕ

attribute [local instance] flippedAdditive flippedObjAdditive

/-- These exactness premises use field freeness and the native flat-tensor theorems. -/
private def tensorExactLeft (X : MC) (_ : Projective X) : (F.obj X).PreservesHomology := by
  letI : Module.Free ℚ X := inferInstance
  letI : Module.Flat ℚ X := inferInstance
  exact Functor.preservesHomology_of_map_exact (tensorLeft X)
    (Module.Flat.lTensor_shortComplex_exact X)

private def tensorExactRight (Y : MC) (_ : Projective Y) : (F.flip.obj Y).PreservesHomology := by
  letI : Module.Free ℚ Y := inferInstance
  letI : Module.Flat ℚ Y := inferInstance
  exact Functor.preservesHomology_of_map_exact (tensorRight Y)
    (Module.Flat.rTensor_shortComplex_exact Y)

private def P : ProjectiveResolution V := ProjectiveResolution.self V

private lemma self_π_zero : P.π.f 0 = 𝟙 V := rfl

private def degreeOne : ChainComplex MC ℕ := (HomologicalComplex.single MC c 1).obj V
private def degreeOneIso : degreeOne.X 1 ≅ V := HomologicalComplex.singleObjXSelf c 1 V

private lemma degreeOne_roundtrip (r : ℚ) :
    degreeOneIso.hom.hom (degreeOneIso.inv.hom r) = r :=
  ConcreteCategory.congr_hom degreeOneIso.inv_hom_id r

private def rightGenerator : (F.obj (degreeOne.X 1)).obj V :=
  degreeOneIso.inv.hom (1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ)

private def leftGenerator : (F.obj V).obj (degreeOne.X 1) :=
  (1 : ℚ) ⊗ₜ[ℚ] degreeOneIso.inv.hom (2 : ℚ)

private def rightDetector : ((F.obj (degreeOne.X 1)).obj V) →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map degreeOneIso.hom.hom (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

private def leftDetector : ((F.obj V).obj (degreeOne.X 1)) →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ) degreeOneIso.hom.hom)

private lemma rightGenerator_value : rightDetector rightGenerator = 2 := by
  simp [rightDetector, rightGenerator, degreeOne_roundtrip]

private lemma leftGenerator_value : leftDetector leftGenerator = 2 := by
  simp [leftDetector, leftGenerator, degreeOne_roundtrip]

private def rightWord : (HomologicalComplex.mapBifunctor degreeOne P.complex F c).X 1 :=
  (HomologicalComplex.ιMapBifunctor degreeOne P.complex F c 1 0 1 (by decide)).hom
    rightGenerator

private def leftWord : (HomologicalComplex.mapBifunctor P.complex degreeOne F c).X 1 :=
  (HomologicalComplex.ιMapBifunctor P.complex degreeOne F c 0 1 1 (by decide)).hom
    leftGenerator

/-- The actual `(1,0)` restriction of the right augmentation has nonzero value two. -/
example : ((rightAugmentation F degreeOne P).f 1).hom rightWord = rightGenerator ∧
    rightDetector (((rightAugmentation F degreeOne P).f 1).hom rightWord) = 2 ∧
    rightGenerator ≠ 0 := by
  have hm : HomologicalComplex.ιMapBifunctor degreeOne P.complex F c 1 0 1 (by decide) ≫
      (rightAugmentation F degreeOne P).f 1 = 𝟙 ((F.obj (degreeOne.X 1)).obj V) := by
    simpa only [self_π_zero, Functor.map_id] using ι_rightAugmentation F degreeOne P 1
  have hv := ConcreteCategory.congr_hom hm rightGenerator
  change ((rightAugmentation F degreeOne P).f 1).hom rightWord = rightGenerator at hv
  refine ⟨hv, ?_, ?_⟩
  · rw [hv]
    exact rightGenerator_value
  · intro h
    have hd := rightGenerator_value
    rw [h, map_zero] at hd
    norm_num at hd

/-- The `(0,1)` restriction of the left augmentation has positive value two. -/
example : ((leftAugmentation F P degreeOne).f 1).hom leftWord = leftGenerator ∧
    leftDetector (((leftAugmentation F P degreeOne).f 1).hom leftWord) = 2 ∧
    leftGenerator ≠ 0 := by
  have hm : HomologicalComplex.ιMapBifunctor P.complex degreeOne F c 0 1 1 (by decide) ≫
      (leftAugmentation F P degreeOne).f 1 = 𝟙 ((F.obj V).obj (degreeOne.X 1)) := by
    simpa only [self_π_zero, Functor.map_id, NatTrans.id_app] using
      ι_leftAugmentation F P degreeOne 1
  have hv := ConcreteCategory.congr_hom hm leftGenerator
  change ((leftAugmentation F P degreeOne).f 1).hom leftWord = leftGenerator at hv
  refine ⟨hv, ?_, ?_⟩
  · rw [hv]
    exact leftGenerator_value
  · intro h
    have hd := leftGenerator_value
    rw [h, map_zero] at hd
    norm_num at hd

private def K : ChainComplex MC ℕ := ((F.obj V).mapHomologicalComplex c).obj P.complex

private lemma K_d_zero : K.d 0 0 = 0 := K.shape 0 0 (by decide)

private lemma K_d_one : K.d 1 0 = 0 := by
  change (F.obj V).map (P.complex.d 1 0) = 0
  simp [P, ProjectiveResolution.self]

/-- The degree-zero raw tensor enters the native kernel of the actual zero differential. -/
private def cycleLift : K.X 0 ⟶ K.cycles 0 :=
  K.liftCycles (𝟙 (K.X 0)) 0 (by simp)
    (by simpa only [Category.id_comp] using K_d_zero)

private def rawCycle (r : ℚ) : K.cycles 0 := cycleLift.hom ((1 : ℚ) ⊗ₜ[ℚ] r)
private def rawClass (r : ℚ) : K.homology 0 := (K.homologyπ 0).hom (rawCycle r)

private lemma rawCycle_inclusion (r : ℚ) :
    (K.iCycles 0).hom (rawCycle r) = (1 : ℚ) ⊗ₜ[ℚ] r := by
  change (cycleLift ≫ K.iCycles 0).hom ((1 : ℚ) ⊗ₜ[ℚ] r) = _
  simp only [cycleLift, HomologicalComplex.liftCycles_i, ModuleCat.hom_id, LinearMap.id_apply]

/-- Its homology decoder uses the earned zero incoming differential of the self resolution. -/
private def homologyDecode : K.homology 0 ⟶ K.X 0 :=
  (K.isoHomologyπ 1 0 (by simp) K_d_one).inv ≫ K.iCycles 0

private lemma π_decode : K.homologyπ 0 ≫ homologyDecode = K.iCycles 0 := by
  simp only [homologyDecode, ← Category.assoc, HomologicalComplex.isoHomologyπ_hom_inv_id,
    Category.id_comp]

private def resolutionComparison := P.isoLeftDerivedObj (F.obj V) 0

private def secondClass (r : ℚ) : ((deriveSecond F 0).obj V).obj V :=
  resolutionComparison.inv.hom (rawClass r)

private def secondDetector : ((deriveSecond F 0).obj V).obj V ⟶ V :=
  resolutionComparison.hom ≫ homologyDecode ≫ ModuleCat.ofHom (TensorProduct.lid ℚ ℚ).toLinearMap

private lemma resolutionComparison_class (r : ℚ) :
    resolutionComparison.hom.hom (secondClass r) = rawClass r :=
  ConcreteCategory.congr_hom resolutionComparison.inv_hom_id (rawClass r)

private lemma secondDetector_value (r : ℚ) : secondDetector.hom (secondClass r) = r := by
  have hp := ConcreteCategory.congr_hom π_decode (rawCycle r)
  change homologyDecode.hom (rawClass r) = (K.iCycles 0).hom (rawCycle r) at hp
  change (TensorProduct.lid ℚ ℚ)
    (homologyDecode.hom (resolutionComparison.hom.hom (secondClass r))) = r
  simp only [resolutionComparison_class, hp, rawCycle_inclusion, TensorProduct.lid_tmul, one_smul]

private lemma secondClass_ne_zero (r : ℚ) (hr : r ≠ 0) : secondClass r ≠ 0 := by
  intro h
  have hv := secondDetector_value r
  rw [h, map_zero] at hv
  exact hr hv.symm

private def triple : V ⟶ V :=
  ModuleCat.ofHom ((3 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

private lemma triple_apply (r : ℚ) : triple.hom r = 3 * r := by
  simp [triple, smul_eq_mul]

private lemma triple_ne_id : triple ≠ 𝟙 V := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℚ)
  norm_num [triple, smul_eq_mul] at hv

private def scalarLift : P.complex ⟶ P.complex := (ChainComplex.single₀ MC).map triple
private def tripleChains : K ⟶ K := ((F.obj V).mapHomologicalComplex c).map scalarLift

private lemma tripleChains_zero : tripleChains.f 0 = (F.obj V).map triple := by
  change (F.obj V).map (((ChainComplex.single₀ MC).map triple).f 0) = _
  rw [ChainComplex.single₀_map_f_zero]

private lemma tripleChains_word (r : ℚ) :
    (tripleChains.f 0).hom ((1 : ℚ) ⊗ₜ[ℚ] r) = (1 : ℚ) ⊗ₜ[ℚ] (3 * r) := by
  simpa only [tripleChains_zero] using
    (show (V ◁ triple).hom ((1 : ℚ) ⊗ₜ[ℚ] r) = (1 : ℚ) ⊗ₜ[ℚ] (3 * r) by
      simp [ModuleCat.whiskerLeft_apply, triple_apply])

private lemma tripleCycles_value (r : ℚ) :
    (HomologicalComplex.cyclesMap tripleChains 0).hom (rawCycle r) = rawCycle (3 * r) := by
  apply (ModuleCat.mono_iff_injective (K.iCycles 0)).mp inferInstance
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i tripleChains 0) (rawCycle r)
  calc
    (K.iCycles 0).hom ((HomologicalComplex.cyclesMap tripleChains 0).hom (rawCycle r)) =
        (tripleChains.f 0).hom ((K.iCycles 0).hom (rawCycle r)) := h
    _ = (tripleChains.f 0).hom ((1 : ℚ) ⊗ₜ[ℚ] r) :=
      congrArg (tripleChains.f 0).hom (rawCycle_inclusion r)
    _ = (1 : ℚ) ⊗ₜ[ℚ] (3 * r) := tripleChains_word r
    _ = (K.iCycles 0).hom (rawCycle (3 * r)) := (rawCycle_inclusion (3 * r)).symm

private lemma tripleHomology_value (r : ℚ) :
    (HomologicalComplex.homologyMap tripleChains 0).hom (rawClass r) = rawClass (3 * r) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality tripleChains 0) (rawCycle r)
  change (HomologicalComplex.homologyMap tripleChains 0).hom (rawClass r) =
    (K.homologyπ 0).hom ((HomologicalComplex.cyclesMap tripleChains 0).hom (rawCycle r)) at h
  exact h.trans (congrArg (K.homologyπ 0).hom (tripleCycles_value r))

private lemma second_map_class (r : ℚ) :
    (((deriveSecond F 0).obj V).map triple).hom (secondClass r) = secondClass (3 * r) := by
  apply (ModuleCat.mono_iff_injective resolutionComparison.hom).mp inferInstance
  have hc : scalarLift.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ triple := by
    simpa only [scalarLift, self_π_zero, Category.comp_id, Category.id_comp] using
      ChainComplex.single₀_map_f_zero triple
  have h := ConcreteCategory.congr_hom
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality triple P P scalarLift hc (F.obj V) 0)
    (secondClass r)
  change resolutionComparison.hom.hom
      ((((deriveSecond F 0).obj V).map triple).hom (secondClass r)) =
    (HomologicalComplex.homologyMap tripleChains 0).hom
      (resolutionComparison.hom.hom (secondClass r)) at h
  calc
    resolutionComparison.hom.hom
        ((((deriveSecond F 0).obj V).map triple).hom (secondClass r)) =
        (HomologicalComplex.homologyMap tripleChains 0).hom (rawClass r) :=
      h.trans (congrArg (HomologicalComplex.homologyMap tripleChains 0).hom
        (resolutionComparison_class r))
    _ = rawClass (3 * r) := tripleHomology_value r
    _ = resolutionComparison.hom.hom (secondClass (3 * r)) :=
      (resolutionComparison_class (3 * r)).symm

private def comparison : ((deriveSecond F 0).obj V).obj V ≅ ((deriveFirst F 0).obj V).obj V :=
  ((balanceIso F tensorExactLeft tensorExactRight 0).app V).app V

private def balancedClass (r : ℚ) : ((deriveFirst F 0).obj V).obj V :=
  comparison.hom.hom (secondClass r)

private lemma comparison_injective : Function.Injective comparison.hom.hom :=
  (ModuleCat.mono_iff_injective comparison.hom).mp inferInstance

private lemma balancedClass_ne_zero (r : ℚ) (hr : r ≠ 0) : balancedClass r ≠ 0 := by
  intro h
  apply secondClass_ne_zero r hr
  apply comparison_injective
  simpa only [balancedClass, map_zero] using h

/-- The independently formed source reads two; the actual derived coefficient map reads six. -/
example : secondDetector.hom (secondClass 2) = 2 ∧ secondClass 2 ≠ 0 ∧
    balancedClass 2 ≠ 0 ∧
    secondDetector.hom ((((deriveSecond F 0).obj V).map triple).hom (secondClass 2)) = 6 := by
  refine ⟨secondDetector_value 2, secondClass_ne_zero 2 (by norm_num),
    balancedClass_ne_zero 2 (by norm_num), ?_⟩
  simpa only [second_map_class, secondDetector_value] using (show (3 : ℚ) * 2 = 6 by norm_num)

/-- Canonical balance respects multiplication by three, with a distinct nonzero target value. -/
example : triple ≠ 𝟙 V ∧
    (((deriveFirst F 0).obj V).map triple).hom (balancedClass 2) = balancedClass 6 ∧
    balancedClass 6 ≠ 0 ∧ balancedClass 6 ≠ balancedClass 2 := by
  have hs : (((deriveSecond F 0).obj V).map triple).hom (secondClass 2) = secondClass 6 := by
    simpa only [show (3 : ℚ) * 2 = 6 by norm_num] using second_map_class 2
  have hn := ConcreteCategory.congr_hom
    (((balanceIso F tensorExactLeft tensorExactRight 0).hom.app V).naturality triple)
    (secondClass 2)
  change comparison.hom.hom ((((deriveSecond F 0).obj V).map triple).hom (secondClass 2)) =
    (((deriveFirst F 0).obj V).map triple).hom (comparison.hom.hom (secondClass 2)) at hn
  refine ⟨triple_ne_id, hn.symm.trans (congrArg comparison.hom.hom hs),
    balancedClass_ne_zero 6 (by norm_num), ?_⟩
  intro h
  have hc : secondClass 6 = secondClass 2 := comparison_injective h
  have hv := congrArg secondDetector.hom hc
  rw [secondDetector_value, secondDetector_value] at hv
  norm_num at hv

/-- The specified self resolutions also give a concrete nonzero resolution-level balance. -/
example :
    let e := resolutionBalanceIso F tensorExactLeft tensorExactRight 0 P P
    e.hom.hom (secondClass 2) ≠ 0 := by
  intro e h
  have he : Function.Injective e.hom.hom :=
    (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have hz : e.hom.hom (secondClass 2) = e.hom.hom 0 := h.trans e.hom.hom.map_zero.symm
  exact secondClass_ne_zero 2 (by norm_num) (he hz)

end HorseshoeCartanReviewClients.TensorBalanceField
