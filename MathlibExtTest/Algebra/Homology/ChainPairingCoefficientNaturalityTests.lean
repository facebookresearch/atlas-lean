/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChainGradedPairingHomology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A nonzero positive-degree chain pairing with coefficient naturality

Take the regular `ZMod 6` module in degree one in each input and use the identity
chain map of their native tensor complex as the pairing. The native cycle classes
represented by `1` and `3` pair to a degree-two class detected as `3`, which is nonzero.
Doubling the right coefficient kills the class represented by `3`. The actual
homology-pairing naturality square identifies this route with the induced tensor
chain map on the nonzero target class.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ZeroObject

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.ChainPairingCoefficientNaturality

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev M : C := 𝟙_ C
private abbrev shape := ComplexShape.down ℕ
private abbrev K : ChainComplex C ℕ := (HomologicalComplex.single C shape 1).obj M
private abbrev B : ChainComplex C ℕ := HomologicalComplex.tensorObj K K
private abbrev P : HomologicalComplex.ChainGradedPairing K K B := 𝟙 B
private def degreeOneIso : K.X 1 ≅ M := HomologicalComplex.singleObjXSelf shape 1 M

private lemma K_d_zero (i j : ℕ) : K.d i j = 0 :=
  HomologicalComplex.single_obj_d shape 1 M i j

private lemma B_d_zero (n : ℕ) : B.d (n + 1) n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n + 1 at h
  change HomologicalComplex.ιTensorObj K K p q (n + 1) h ≫ B.d (n + 1) n = _
  rw [CategoryTheory.Limits.comp_zero, HomologicalComplex.ιTensorObj_comp_d_down_nat]
  simp [MonoidalCategory.tensorHom_def]

private lemma input_closed : degreeOneIso.inv ≫ K.d 1 0 = 0 :=
  (congrArg (fun f : K.X 1 ⟶ K.X 0 => degreeOneIso.inv ≫ f) (K_d_zero 1 0)).trans comp_zero

private def cyclesMap : M ⟶ K.cycles 1 :=
  K.liftCycles degreeOneIso.inv 0 (ChainComplex.next_nat_succ 0) input_closed

private lemma cyclesMap_i : cyclesMap ≫ K.iCycles 1 = degreeOneIso.inv :=
  K.liftCycles_i degreeOneIso.inv 0 (ChainComplex.next_nat_succ 0) input_closed

private def classMap : M ⟶ K.homology 1 := cyclesMap ≫ K.homologyπ 1
private def oneClass : K.homology 1 := classMap.hom (1 : R)
private def threeClass : K.homology 1 := classMap.hom (3 : R)
private abbrev multiplication : M ⊗ M ⟶ M := (λ_ M).hom

private lemma multiplication_tmul (x y : R) : multiplication.hom (x ⊗ₜ[R] y) = x * y := by
  change (TensorProduct.lid R R) (x ⊗ₜ[R] y) = x * y
  exact TensorProduct.lid_tmul y x

private def summandMap (p q : ℕ) (_h : p + q = 2) : K.X p ⊗ K.X q ⟶ M := by
  by_cases hp : p = 1
  · subst p
    by_cases hq : q = 1
    · subst q
      exact (degreeOneIso.hom ⊗ₘ degreeOneIso.hom) ≫ multiplication
    · exact 0
  · exact 0

private def rawDetector : B.X 2 ⟶ M :=
  HomologicalComplex.mapBifunctorDesc (K₁ := K) (K₂ := K)
    (F := curriedTensor C) (c := shape) (j := 2) summandMap

private lemma inclusion_detector :
    HomologicalComplex.ιTensorObj K K 1 1 2 rfl ≫ rawDetector =
      (degreeOneIso.hom ⊗ₘ degreeOneIso.hom) ≫ multiplication := by
  have h := HomologicalComplex.ι_mapBifunctorDesc (K₁ := K) (K₂ := K)
    (F := curriedTensor C) (c := shape) (j := 2) (f := summandMap) 1 1 rfl
  exact h.trans (by simp [summandMap])

private def cycleDetector : B.cycles 2 ⟶ M := B.iCycles 2 ≫ rawDetector

private lemma cycleDetector_boundary : B.toCycles 3 2 ≫ cycleDetector = 0 :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : B.X 3 ⟶ B.X 2 => f ≫ rawDetector) (B.toCycles_i (i := 3) (j := 2))).trans
      ((congrArg (fun f : B.X 3 ⟶ B.X 2 => f ≫ rawDetector) (B_d_zero 2)).trans zero_comp))

private def detectorData := CokernelCofork.IsColimit.desc'
  (B.homologyIsCokernel (i := 3) (j := 2) (ChainComplex.prev ℕ 2))
    cycleDetector cycleDetector_boundary

private def detector : B.homology 2 ⟶ M := detectorData.val
private lemma homologyπ_detector : B.homologyπ 2 ≫ detector = cycleDetector := detectorData.property
private abbrev pairing := P.pairHomologyOfChainMap 1 1

private lemma identity_pair : P.pair 1 1 = HomologicalComplex.ιTensorObj K K 1 1 2 rfl :=
  Category.comp_id _

private lemma pairing_detector :
    (classMap ⊗ₘ classMap) ≫ pairing ≫ detector = multiplication := by
  have ht : classMap ⊗ₘ classMap =
      (cyclesMap ⊗ₘ cyclesMap) ≫ (K.homologyπ 1 ⊗ₘ K.homologyπ 1) :=
    (MonoidalCategory.tensorHom_comp_tensorHom cyclesMap cyclesMap
      (K.homologyπ 1) (K.homologyπ 1)).symm
  have hc : (cyclesMap ⊗ₘ cyclesMap) ≫ (K.iCycles 1 ⊗ₘ K.iCycles 1) =
      degreeOneIso.inv ⊗ₘ degreeOneIso.inv := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, cyclesMap_i]
  have hi : (degreeOneIso.inv ⊗ₘ degreeOneIso.inv) ≫
      (degreeOneIso.hom ⊗ₘ degreeOneIso.hom) = 𝟙 (M ⊗ M) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, degreeOneIso.inv_hom_id]
    exact MonoidalCategory.id_tensorHom_id M M
  rw [ht]
  simp only [Category.assoc]
  rw [P.tensor_homologyπ_comp_pairHomologyOfChainMap_assoc, homologyπ_detector]
  change (cyclesMap ⊗ₘ cyclesMap) ≫ P.pairCyclesOfChainMap 1 1 ≫ B.iCycles 2 ≫ rawDetector = _
  rw [P.pairCyclesOfChainMap_i_assoc]
  rw [← Category.assoc (cyclesMap ⊗ₘ cyclesMap) (K.iCycles 1 ⊗ₘ K.iCycles 1), hc]
  rw [identity_pair, inclusion_detector]
  rw [← Category.assoc, hi, Category.id_comp]

private def pairedClass : B.homology 2 := pairing.hom (oneClass ⊗ₜ[R] threeClass)

private lemma detected : detector.hom pairedClass = (3 : R) := by
  have h := ConcreteCategory.congr_hom pairing_detector ((1 : R) ⊗ₜ[R] (3 : R))
  have ht : (classMap ⊗ₘ classMap).hom ((1 : R) ⊗ₜ[R] (3 : R)) =
      oneClass ⊗ₜ[R] threeClass := by
    rw [ModuleCat.hom_tensorHom, TensorProduct.map_tmul]
    rfl
  change detector.hom (pairing.hom ((classMap ⊗ₘ classMap).hom
    ((1 : R) ⊗ₜ[R] (3 : R)))) = multiplication.hom ((1 : R) ⊗ₜ[R] (3 : R)) at h
  exact (congrArg (fun z => detector.hom (pairing.hom z)) ht).symm.trans
    (h.trans ((multiplication_tmul 1 3).trans (one_mul _)))

private lemma paired_ne_zero : pairedClass ≠ 0 := by
  intro h
  exact (by decide : (3 : R) ≠ 0) (detected.symm.trans
    ((congrArg detector.hom h).trans detector.hom.map_zero))

private abbrev rightCoefficient : K ⟶ K := 𝟙 K + 𝟙 K
private abbrev targetCoefficient : B ⟶ B := HomologicalComplex.tensorHom (𝟙 K) rightCoefficient

private lemma threeClass_twice : threeClass + threeClass = 0 :=
  (classMap.hom.map_add (3 : R) 3).symm.trans
    ((congrArg classMap.hom (by decide : (3 : R) + 3 = 0)).trans classMap.hom.map_zero)

private lemma right_class_zero :
    (HomologicalComplex.homologyMap rightCoefficient 1).hom threeClass = 0 := by
  have h : HomologicalComplex.homologyMap rightCoefficient 1 =
      𝟙 (K.homology 1) + 𝟙 (K.homology 1) :=
    (Functor.map_add (HomologicalComplex.homologyFunctor C shape 1)
      (f := (𝟙 K : K ⟶ K)) (g := (𝟙 K : K ⟶ K))).trans
      (congrArg (fun f : K.homology 1 ⟶ K.homology 1 => f + f)
        ((HomologicalComplex.homologyFunctor C shape 1).map_id K))
  exact (congrArg (fun f : K.homology 1 ⟶ K.homology 1 => f.hom threeClass) h).trans
    threeClass_twice

private lemma pairing_naturality (p q : ℕ) :
    P.pair p q ≫ targetCoefficient.f (p + q) =
      ((𝟙 K : K ⟶ K).f p ⊗ₘ rightCoefficient.f q) ≫ P.pair p q := by
  have h : HomologicalComplex.tensorHom (𝟙 K) rightCoefficient ≫ P = P ≫ targetCoefficient :=
    (Category.comp_id targetCoefficient).trans (Category.id_comp targetCoefficient).symm
  exact (HomologicalComplex.ChainGradedPairing.pair_naturality
    P P (𝟙 K) rightCoefficient targetCoefficient h p q).symm

private lemma homology_naturality :
    (HomologicalComplex.homologyMap (𝟙 K) 1 ⊗ₘ
        HomologicalComplex.homologyMap rightCoefficient 1) ≫ pairing =
      pairing ≫ HomologicalComplex.homologyMap targetCoefficient 2 :=
  P.pairHomologyOfChainMap_naturality P (𝟙 K) rightCoefficient targetCoefficient
    pairing_naturality 1 1

private lemma target_class_zero :
    (HomologicalComplex.homologyMap targetCoefficient 2).hom pairedClass = 0 := by
  have h := ConcreteCategory.congr_hom homology_naturality (oneClass ⊗ₜ[R] threeClass)
  have ht : (HomologicalComplex.homologyMap (𝟙 K) 1 ⊗ₘ
      HomologicalComplex.homologyMap rightCoefficient 1).hom
        (oneClass ⊗ₜ[R] threeClass) = 0 := by
    rw [ModuleCat.hom_tensorHom, TensorProduct.map_tmul, right_class_zero,
      TensorProduct.tmul_zero]
  change pairing.hom ((HomologicalComplex.homologyMap (𝟙 K) 1 ⊗ₘ
      HomologicalComplex.homologyMap rightCoefficient 1).hom
        (oneClass ⊗ₜ[R] threeClass)) =
    (HomologicalComplex.homologyMap targetCoefficient 2).hom pairedClass at h
  exact h.symm.trans ((congrArg pairing.hom ht).trans pairing.hom.map_zero)

example : oneClass ≠ 0 := by
  intro h
  apply paired_ne_zero
  change pairing.hom (oneClass ⊗ₜ[R] threeClass) = 0
  rw [h, TensorProduct.zero_tmul]
  exact pairing.hom.map_zero

example : threeClass ≠ 0 := by
  intro h
  apply paired_ne_zero
  change pairing.hom (oneClass ⊗ₜ[R] threeClass) = 0
  rw [h, TensorProduct.tmul_zero]
  exact pairing.hom.map_zero

example : detector.hom pairedClass = (3 : R) ∧ pairedClass ≠ 0 := ⟨detected, paired_ne_zero⟩

example : (HomologicalComplex.homologyMap rightCoefficient 1).hom threeClass = 0 := right_class_zero

example : (HomologicalComplex.homologyMap targetCoefficient 2).hom pairedClass = 0 :=
  target_class_zero

example :
    (HomologicalComplex.homologyMap (𝟙 K) 1 ⊗ₘ
      HomologicalComplex.homologyMap rightCoefficient 1) ≫ pairing =
      pairing ≫ HomologicalComplex.homologyMap targetCoefficient 2 := homology_naturality

example : detector.hom ((HomologicalComplex.homologyMap targetCoefficient 2).hom pairedClass) = 0 :=
  (congrArg detector.hom target_class_zero).trans detector.hom.map_zero

section AdditivePairingRegression

universe v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
  [(curriedTensor D).Additive] [∀ X : D, ((curriedTensor D).obj X).Additive]
  {L₁ L₂ L₃ : ChainComplex D ℕ} [L₁.HasTensor L₂]
  [L₁.HasHomology 1] [L₂.HasHomology 1]

-- The public law must recover monoidal preadditivity from the two additive inputs.
example (A : HomologicalComplex.ChainGradedPairing L₁ L₂ L₃) :
    ((L₁.iCycles 1 ⊗ₘ L₂.iCycles 1) ≫ A.pair 1 1) ≫
      L₃.d (1 + 1) ((ComplexShape.down ℕ).next (1 + 1)) = 0 :=
  A.cycles_d_of_chainMap 1 1

end AdditivePairingRegression

end MathlibExtTest.ChainPairingCoefficientNaturality
