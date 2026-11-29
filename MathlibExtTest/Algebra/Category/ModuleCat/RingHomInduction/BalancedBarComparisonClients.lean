/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import
  MathlibExt.Algebra.Category.ModuleCat.RingHomInduction.BalancedRelativeResolutionComparison
import MathlibExt.Algebra.Category.ModuleCat.RingHomInduction.BalancedRelativeResolutionComparison.Coherence
import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.ZMod.Basic

/-!
# A torsion coefficient in the balanced induction bar comparison

The identity homomorphism of the integers has the actual induction bar of the integer module.
Its comparison target is the integer module in degree zero, with an identity augmentation and
an explicitly constructed contraction. Balanced tensoring uses the right coefficient ZMod 6.
The descended multiplication pairing detects a nonzero degree-zero bar class. Multiplication
by two in the coefficient preserves a nonzero class, while multiplication by three kills it.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ModuleCat.RingHomInduction MulOpposite

namespace MathlibExtTest.ModuleCat.BalancedBarComparisonClients

private def unopInt : ℤᵐᵒᵖ →+* ℤ where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_mul' a b := mul_comm (MulOpposite.unop b) (MulOpposite.unop a)
  map_zero' := rfl
  map_add' _ _ := rfl

local instance : Module ℤᵐᵒᵖ (ZMod 6) := Module.compHom (ZMod 6) unopInt

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.of ℤ (ZMod 6)
private abbrev M := ModuleCat.of ℤᵐᵒᵖ (ZMod 6)
private abbrev N := ModuleCat.of ℤ ℤ
private abbrev φ : ℤ →+* ℤ := RingHom.id ℤ
private abbrev U : C ⥤ C := ModuleCat.restrictScalars φ
private abbrev adj := ModuleCat.induceRestrictScalarsAdj.{0, 0, 0} φ
private abbrev P : ChainComplex C ℕ := (ChainComplex.single₀ C).obj N
private abbrev β : P ⟶ (ChainComplex.single₀ C).obj N := 𝟙 P

/-- The identity section and zero positive operators earn the augmentation splitting. -/
private def σ : Functor.AugmentationSplit U P N β where
  section_ := 𝟙 (U.obj N)
  s _ := 0
  section_comp := by
    change (𝟙 (U.obj N)) ≫ U.map (𝟙 N) = 𝟙 (U.obj N)
    rw [U.map_id, Category.id_comp]
  zero := by
    change U.map (𝟙 (P.X 0)) ≫ 𝟙 (U.obj (P.X 0)) +
      (0 : U.obj (P.X 0) ⟶ U.obj (P.X 1)) ≫ U.map (P.d 1 0) = 𝟙 (U.obj (P.X 0))
    simp only [U.map_id, Category.id_comp, Limits.zero_comp, add_zero]
  succ n := by
    simp only [Limits.zero_comp, Limits.comp_zero, add_zero]
    have hzero : (𝟙 (P.X (n + 1))) = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 N
        (n + 1) (Nat.succ_ne_zero n)).eq_of_src _ _
    have hmap := congrArg U.map hzero
    simpa only [U.map_id, U.map_zero] using hmap.symm

private abbrev T : C ⥤ C := ModuleCat.BalancedTensor.functor ℤ ℤ M

local instance : T.Additive := ModuleCat.BalancedTensor.additive ℤ ℤ M

private abbrev rawBar : ChainComplex C ℕ := adj.freeBarResolutionChain N
private abbrev bar : ChainComplex C ℕ := balancedFreeBarChain.{0, 0, 0, 0} φ M N
private abbrev ε : rawBar ⟶ P := adj.freeBarResolutionAugmentation N
private abbrev K : ChainComplex C ℕ := Functor.mappedResolution T P
private abbrev tensorAug : bar ⟶ K := (T.mapHomologicalComplex (.down ℕ)).map ε

private lemma target_d (i j : ℕ) : K.d i j = 0 := by
  change T.map (P.d i j) = 0
  rw [HomologicalComplex.single_obj_d, T.map_zero]

private abbrev targetIso : K.homology 0 ≅ T.obj N :=
  zeroDifferentialHomologyIso K 0 target_d

private lemma target_π_iso : K.homologyπ 0 ≫ targetIso.hom = K.iCycles 0 := by
  let H := zeroDifferentialHomologyData K 0 target_d
  change (K.sc 0).homologyπ ≫ H.homologyIso.hom = (K.sc 0).iCycles
  exact H.homologyπ_comp_homologyIso_hom.trans H.cyclesIso_hom_comp_i

private abbrev pairing : (ZMod 6) →ₗ[ℤ] ℤ →ₗ[ℤ] ZMod 6 :=
  (LinearMap.lsmul ℤ (ZMod 6)).flip

private lemma pairing_balanced (r : ℤ) (a : ZMod 6) (n : ℤ) :
    pairing (MulOpposite.op r • a) n = pairing a (r • n) := by
  change n • (r • a) = (r * n) • a
  rw [smul_smul, mul_comm n r]

/-- Evaluation descends through the actual balancing relations, rather than a result hypothesis. -/
private def evaluation : T.obj N ⟶ D :=
  ModuleCat.ofHom (TensorProduct.Balanced.lift pairing pairing_balanced)

private lemma evaluation_mk (a : ZMod 6) (n : ℤ) :
    evaluation.hom (TensorProduct.Balanced.mk ℤ ℤ M N a n) = n • a :=
  TensorProduct.Balanced.lift_mk pairing pairing_balanced a n

private def word (a : ZMod 6) : bar.X 0 :=
  letI : Module ℤ (rawBar.X 0) := Module.compHom (rawBar.X 0) (algebraMap ℤ ℤ)
  TensorProduct.Balanced.mk ℤ ℤ M (rawBar.X 0) a (tensor φ (U.obj N) (1 : ℤ) (1 : ℤ))

private lemma bar_d_zero (j : ℕ) : bar.d 0 j = 0 :=
  bar.shape 0 j (by change ¬ j + 1 = 0; exact Nat.succ_ne_zero j)

private abbrev cyclesIso : bar.cycles 0 ≅ bar.X 0 :=
  bar.iCyclesIso 0 ((ComplexShape.down ℕ).next 0) rfl (bar_d_zero _)

/-- A genuine bar homology class of a balanced degree-zero word. -/
private def barClass (a : ZMod 6) : bar.homology 0 :=
  (bar.homologyπ 0).hom (cyclesIso.inv.hom (word a))

private abbrev comparison : bar.homology 0 ⟶ K.homology 0 :=
  balancedBarComparisonHomologyMap.{0, 0, 0, 0} φ M N N P β σ (𝟙 N) 0

private lemma comparison_eq_augmentation : comparison = homologyMap tensorAug 0 :=
  balancedBarComparisonHomologyMap_eq_of_augmentation φ M N N P β σ (𝟙 N) ε
    (by
      have h : (ChainComplex.single₀ C).map (𝟙 N) = (𝟙 P : P ⟶ P) :=
        (ChainComplex.single₀ C).map_id N
      change ε ≫ 𝟙 P = ε ≫ (ChainComplex.single₀ C).map (𝟙 N)
      exact congrArg (fun f : P ⟶ P => ε ≫ f) h.symm) 0

private lemma augmentation_word (a : ZMod 6) :
    (tensorAug.f 0).hom (word a) = TensorProduct.Balanced.mk ℤ ℤ M N a (1 : ℤ) := by
  have h := balancedFreeBar_augmentation_zero φ M N a (1 : ℤ) (1 : ℤ)
  dsimp only at h
  change (tensorAug.f 0).hom (word a) =
    TensorProduct.Balanced.mk ℤ ℤ M N a ((1 : ℤ) • (1 : ℤ)) at h
  exact h.trans (congrArg (fun x : ℤ => TensorProduct.Balanced.mk ℤ ℤ M N a x)
    (one_smul ℤ (1 : ℤ)))

private lemma comparison_word (a : ZMod 6) :
    targetIso.hom.hom (comparison.hom (barClass a)) =
      TensorProduct.Balanced.mk ℤ ℤ M N a (1 : ℤ) := by
  rw [comparison_eq_augmentation]
  have hmap : bar.homologyπ 0 ≫ homologyMap tensorAug 0 ≫ targetIso.hom =
      bar.iCycles 0 ≫ tensorAug.f 0 := by
    have hπ : bar.homologyπ 0 ≫ homologyMap tensorAug 0 =
        cyclesMap tensorAug 0 ≫ K.homologyπ 0 := homologyπ_naturality tensorAug 0
    exact (Category.assoc (bar.homologyπ 0) (homologyMap tensorAug 0) targetIso.hom).symm.trans
      ((congrArg (fun f : bar.cycles 0 ⟶ K.homology 0 => f ≫ targetIso.hom) hπ).trans
        ((Category.assoc (cyclesMap tensorAug 0) (K.homologyπ 0) targetIso.hom).trans
          ((congrArg (fun f : K.cycles 0 ⟶ K.X 0 => cyclesMap tensorAug 0 ≫ f)
            target_π_iso).trans (cyclesMap_i tensorAug 0))))
  have hcycle : (bar.iCycles 0).hom (cyclesIso.inv.hom (word a)) = word a := by
    have hi : cyclesIso.inv ≫ bar.iCycles 0 = 𝟙 (bar.X 0) :=
      bar.iCyclesIso_inv_hom_id 0 ((ComplexShape.down ℕ).next 0) rfl (bar_d_zero _)
    have hx : (cyclesIso.inv ≫ bar.iCycles 0) (word a) = word a :=
      (congrArg (fun f : bar.X 0 ⟶ bar.X 0 => f (word a)) hi).trans
        (ModuleCat.id_apply (bar.X 0) (word a))
    exact (ModuleCat.comp_apply cyclesIso.inv (bar.iCycles 0) (word a)).symm.trans hx
  let z := cyclesIso.inv.hom (word a)
  have hleft : (bar.homologyπ 0 ≫ homologyMap tensorAug 0 ≫ targetIso.hom) z =
      targetIso.hom.hom ((homologyMap tensorAug 0).hom ((bar.homologyπ 0).hom z)) :=
    (ModuleCat.comp_apply (bar.homologyπ 0) (homologyMap tensorAug 0 ≫ targetIso.hom) z).trans
      (ModuleCat.comp_apply (homologyMap tensorAug 0) targetIso.hom ((bar.homologyπ 0).hom z))
  have hpoint := congrArg (fun f : bar.cycles 0 ⟶ T.obj N => f z) hmap
  have hright : (bar.iCycles 0 ≫ tensorAug.f 0) z =
      (tensorAug.f 0).hom ((bar.iCycles 0).hom z) :=
    ModuleCat.comp_apply (bar.iCycles 0) (tensorAug.f 0) z
  exact hleft.symm.trans (hpoint.trans (hright.trans
    ((congrArg (tensorAug.f 0).hom hcycle).trans (augmentation_word a))))

private lemma comparison_value (a : ZMod 6) :
    evaluation.hom (targetIso.hom.hom (comparison.hom (barClass a))) = a := by
  rw [comparison_word, evaluation_mk, one_smul]

private abbrev coefficientMap (n : ℕ) : M ⟶ M := n • 𝟙 M

private lemma coefficientMap_apply (n : ℕ) (a : ZMod 6) :
    (coefficientMap n).hom a = n • a := by
  simp only [coefficientMap, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply]

private lemma coefficient_coordinates (g : M ⟶ M) (x : K.homology 0) :
    targetIso.hom.hom ((balancedCoefficientHomologyMap g P 0).hom x) =
      ((balancedCoefficientNatTrans g).app N).hom (targetIso.hom.hom x) := by
  have h : balancedCoefficientHomologyMap g P 0 ≫ targetIso.hom =
      targetIso.hom ≫ (balancedCoefficientNatTrans g).app N :=
    zeroDifferentialHomologyIso_naturality (balancedCoefficientChainMap g P) 0 target_d target_d
  have hx := congrArg (fun f : K.homology 0 ⟶ T.obj N => f.hom x) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hx

private lemma coefficient_word (g : M ⟶ M) (a : ZMod 6) :
    targetIso.hom.hom ((balancedCoefficientHomologyMap g P 0).hom
      (comparison.hom (barClass a))) = TensorProduct.Balanced.mk ℤ ℤ M N (g.hom a) (1 : ℤ) := by
  rw [coefficient_coordinates, comparison_word]
  exact balancedCoefficientNatTrans_mk g N a (1 : ℤ)

example : σ.section_ ≫ U.map (β.f 0) = 𝟙 (U.obj N) ∧ σ.s 0 = 0 :=
  ⟨σ.section_comp, rfl⟩

example : comparison = homologyMap tensorAug 0 := comparison_eq_augmentation

example : evaluation.hom ((tensorAug.f 0).hom (word (2 : ZMod 6))) = (2 : ZMod 6) := by
  rw [augmentation_word, evaluation_mk, one_smul]

example : evaluation.hom (targetIso.hom.hom (comparison.hom (barClass (1 : ZMod 6)))) =
    (1 : ZMod 6) := comparison_value _

example : barClass (1 : ZMod 6) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : bar.homology 0 =>
    evaluation.hom (targetIso.hom.hom (comparison.hom x))) h
  simp only [map_zero] at h0
  exact (by decide : (1 : ZMod 6) ≠ 0) ((comparison_value _).symm.trans h0)

example : coefficientMap 2 ≠ 𝟙 M := by
  intro h
  have hx := congrArg (fun f : M ⟶ M => f.hom (1 : ZMod 6)) h
  simp only [coefficientMap_apply, ModuleCat.hom_id, LinearMap.id_apply, nsmul_eq_mul,
    mul_one] at hx
  exact (by decide : (2 : ZMod 6) ≠ 1) hx

example : comparison ≫ balancedCoefficientHomologyMap (coefficientMap 2) P 0 =
    balancedCoefficientHomologyMap (coefficientMap 2) rawBar 0 ≫ comparison :=
  balancedBarComparisonHomologyMap_coefficient_naturality φ (coefficientMap 2) N N P β σ
    (𝟙 N) 0

example : evaluation.hom (targetIso.hom.hom
      ((balancedCoefficientHomologyMap (coefficientMap 2) P 0).hom
        (comparison.hom (barClass (1 : ZMod 6))))) = (2 : ZMod 6) ∧
    (balancedCoefficientHomologyMap (coefficientMap 2) P 0).hom
      (comparison.hom (barClass (1 : ZMod 6))) ≠ 0 := by
  have hv : evaluation.hom (targetIso.hom.hom
      ((balancedCoefficientHomologyMap (coefficientMap 2) P 0).hom
        (comparison.hom (barClass (1 : ZMod 6))))) = (2 : ZMod 6) := by
    rw [coefficient_word, evaluation_mk, one_smul, coefficientMap_apply, nsmul_eq_mul, mul_one]
    decide
  refine ⟨hv, ?_⟩
  intro h
  have h0 := congrArg (fun x : K.homology 0 => evaluation.hom (targetIso.hom.hom x)) h
  simp only [map_zero] at h0
  exact (by decide : (2 : ZMod 6) ≠ 0) (hv.symm.trans h0)

example : (balancedCoefficientHomologyMap (coefficientMap 3) P 0).hom
    ((balancedCoefficientHomologyMap (coefficientMap 2) P 0).hom
      (comparison.hom (barClass (1 : ZMod 6)))) = 0 := by
  let y := (balancedCoefficientHomologyMap (coefficientMap 3) P 0).hom
    ((balancedCoefficientHomologyMap (coefficientMap 2) P 0).hom
      (comparison.hom (barClass (1 : ZMod 6))))
  have hcoef : (coefficientMap 3).hom ((coefficientMap 2).hom (1 : ZMod 6)) = 0 := by
    have h2 : (coefficientMap 2).hom (1 : ZMod 6) = (2 : ℕ) • (1 : ZMod 6) :=
      coefficientMap_apply 2 (1 : ZMod 6)
    have h3 : (coefficientMap 3).hom ((coefficientMap 2).hom (1 : ZMod 6)) =
        (3 : ℕ) • (coefficientMap 2).hom (1 : ZMod 6) :=
      coefficientMap_apply 3 ((coefficientMap 2).hom (1 : ZMod 6))
    exact h3.trans ((congrArg (fun x : ZMod 6 => (3 : ℕ) • x) h2).trans
      (by decide : (3 : ℕ) • ((2 : ℕ) • (1 : ZMod 6)) = 0))
  have hy : targetIso.hom.hom y = 0 := by
    dsimp only [y]
    rw [coefficient_coordinates, coefficient_word, balancedCoefficientNatTrans_mk, hcoef]
    exact ((TensorProduct.Balanced.mk ℤ ℤ M N).flip (1 : ℤ)).map_zero
  have hinv := congrArg targetIso.inv.hom hy
  have hid := congrArg (fun f : K.homology 0 ⟶ K.homology 0 => f.hom y)
    targetIso.hom_inv_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] at hid
  change y = 0
  exact hid.symm.trans (hinv.trans (map_zero targetIso.inv.hom))

end MathlibExtTest.ModuleCat.BalancedBarComparisonClients
