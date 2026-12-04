/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.Hochschild.AugmentedHochschildCoefficients
import MathlibExt.Algebra.Homology.Hochschild.ProperShuffleAugmentedRetract
import MathlibExt.Algebra.Homology.Hochschild.ProperShuffleEulerianNaturality
import MathlibExt.Algebra.Homology.Hochschild.CanonicalProperShuffleCotangentComparison
import MathlibExt.AlgebraicTopology.AugmentedChainTotal
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Concrete augmented coefficient and proper-shuffle comparisons

For B = ℚ[X] and M = ℚ with X acting as 1, let P = B[T] be augmented by T ↦ 1.
The coefficient augmentation retains the coefficient of 1 ⊗ T. The Eulerian section and
projection split its actual quotient class and commute with T ↦ T². The same setting
instantiates the canonical polynomial total comparison. A constant augmented chain diagram
retains the nonzero coefficient 1 under its bicomplex and total augmentations.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open ModuleCat.Algebra.Hochschild.Symmetric
open ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle
open ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra
open scoped TensorProduct Simplicial

namespace ProperCotangentAugmentedTests

private abbrev k := ℚ
private abbrev R := Polynomial k
private abbrev P := Polynomial R
private abbrev B : CommAlgCat.{0} k := CommAlgCat.of k R
private abbrev evalB : R →ₐ[k] ℚ := Polynomial.aeval (1 : k)
private abbrev evalT : P →ₐ[R] R := Polynomial.aeval (1 : R)
private abbrev phiB : P →ₐ[R] P := Polynomial.aeval ((Polynomial.X : P) ^ 2)
private abbrev phi : P →ₐ[k] P := phiB.restrictScalars k
private abbrev ε : P →ₐ[k] R := evalT.restrictScalars k
private abbrev U : Over B := Over.mk (CommAlgCat.ofHom ε)
private abbrev T : P := Polynomial.X

private lemma augmented_square : evalT.comp phiB = evalT := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, phiB, Polynomial.aeval_X, map_pow, one_pow]

private def f : U ⟶ U := Over.homMk (CommAlgCat.ofHom phi) (by
  apply CommAlgCat.hom_ext
  change (evalT.comp phiB).restrictScalars k = evalT.restrictScalars k
  exact congrArg (fun g : P →ₐ[R] R => g.restrictScalars k) augmented_square)

local instance : Module R ℚ := Module.compHom ℚ evalB.toRingHom
local instance : IsScalarTower k R ℚ where
  smul_assoc r b m := by
    change evalB (r • b) * m = r * (evalB b * m)
    rw [map_smul]
    exact mul_assoc r (evalB b) m
local instance : SMulCommClass k R ℚ where
  smul_comm r b m := mul_left_comm r (evalB b) m
local instance : Module P ℚ := coefficientModule k B ℚ U
local instance : IsScalarTower k P ℚ := coefficientTower k B ℚ U
local instance : SMulCommClass k P ℚ := coefficientCommutes k B ℚ U

attribute [local instance] coefficientModule coefficientCommutes coefficientTower

private abbrev HC := (AugmentedCoefficients.functor k B ℚ).obj U
private abbrev QC := (fullQuotientFunctor k B ℚ).obj U
private abbrev π := (fullProjectionNat k B ℚ).app U
private abbrev s := (fullSectionNat k B ℚ).app U
private def word (p : P) : HC.X 1 :=
  (1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => p)
private def wordClass (p : P) : QC.X 1 := (π.f 1).hom (word p)
private def terminalWord : (AugmentedCoefficients.terminalComplex k B ℚ).X 1 :=
  (1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : B))

private lemma terminal_T :
    (AugmentedCoefficients.toTerminal k B U).left.hom T = (1 : B) := by
  change evalT (Polynomial.X : P) = (1 : R)
  exact Polynomial.aeval_X _

private lemma coefficient_augmentation_value :
    (((AugmentedCoefficients.augmentationNat k B ℚ).app U).f 1).hom (word T) =
      terminalWord := by
  change ((AugmentedCoefficients.map k B ℚ
    (AugmentedCoefficients.toTerminal k B U)).f 1).hom
      ((1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => T)) =
        (1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : B))
  simpa only [terminal_T] using AugmentedCoefficients.map_tprod k B ℚ
    (AugmentedCoefficients.toTerminal k B U) 1 1 (fun _ : Fin 1 => T)

example : (((AugmentedCoefficients.augmentationNat k B ℚ).app U).f 1).hom (word T) =
    terminalWord := coefficient_augmentation_value

private abbrev algebraDiagram : Over ((SimplicialObject.const (CommAlgCat.{0} k)).obj B) :=
  Over.mk ((SimplicialObject.const (CommAlgCat.{0} k)).map U.hom)

example : (((AugmentedCoefficients.simplicialAugmentation k B ℚ algebraDiagram).app
    (op ⦋0⦌)).f 1).hom (word T) = terminalWord := by
  change (((AugmentedCoefficients.augmentationNat k B ℚ).app U).f 1).hom (word T) = _
  exact coefficient_augmentation_value

example : (π.f 1).hom ((s.f 1).hom (wordClass T)) = wordClass T := by
  have h : s ≫ π = 𝟙 QC := congrArg
    (fun η : fullQuotientFunctor k B ℚ ⟶ fullQuotientFunctor k B ℚ => η.app U)
      (fullFunctorRetract k B ℚ).retract
  have hn : s.f 1 ≫ π.f 1 = 𝟙 (QC.X 1) :=
    congrArg (fun ψ : QC ⟶ QC => ψ.f 1) h
  have hv := ConcreteCategory.congr_hom hn (wordClass T)
  exact hv

private abbrev β := chainMap k f.left.hom (LinearMap.id : ℚ →ₗ[k] ℚ)
  (coefficientCompatibility k B ℚ f)
private abbrev Γ := originalAlgebraCoefficientChainMap k f.left.hom
  (LinearMap.id : ℚ →ₗ[k] ℚ) (coefficientCompatibility k B ℚ f)
private abbrev mapR := mapRetract k f.left.hom (LinearMap.id : ℚ →ₗ[k] ℚ)
  (coefficientCompatibility k B ℚ f)

example : (Γ.f 1).hom ((mapR.i.left.f 1).hom (wordClass T)) =
    (mapR.i.right.f 1).hom ((β.f 1).hom (wordClass T)) := by
  have h : mapR.i.left ≫ Γ = β ≫ mapR.i.right := mapR.i_w
  have hn := congrArg (fun ψ : QC ⟶ HC => ψ.f 1) h
  exact ConcreteCategory.congr_hom hn (wordClass T)

private abbrev quotientDiagram := positiveQuotientAugmented k B ℚ algebraDiagram
private abbrev hochschildDiagram := positiveHochschildAugmented k B ℚ algebraDiagram
private abbrev augmentedR := positiveAugmentedRetract k B ℚ algebraDiagram
private def positiveClass : (quotientDiagram.left.obj (op ⦋0⦌)).X 0 := wordClass T

example : quotientDiagram.left = simplicialDiagram k B ℚ algebraDiagram := rfl

example : ((augmentedR.r.left.app (op ⦋0⦌)).f 0).hom
    (((augmentedR.i.left.app (op ⦋0⦌)).f 0).hom positiveClass) = positiveClass := by
  have h : augmentedR.i.left ≫ augmentedR.r.left = 𝟙 quotientDiagram.left :=
    congrArg (fun ψ : quotientDiagram ⟶ quotientDiagram => ψ.left) augmentedR.retract
  have hn := congrArg
    (fun η : quotientDiagram.left ⟶ quotientDiagram.left => (η.app (op ⦋0⦌)).f 0) h
  exact ConcreteCategory.congr_hom hn positiveClass

example : QuasiIso (Canonical.totalMap k B ℚ) := inferInstance

example (x : (Canonical.totalComplex k B ℚ).homology 0) :
    (Canonical.totalHomologyIso k B ℚ 0).inv.hom
      ((Canonical.totalHomologyIso k B ℚ 0).hom.hom x) = x := by
  exact ConcreteCategory.congr_hom (Canonical.totalHomologyIso k B ℚ 0).hom_inv_id x

private abbrev C := ModuleCat.{0} k
private abbrev V : C := ModuleCat.of k k
private abbrev K := (ChainComplex.single₀ C).obj V
private def constantDiagram : SimplicialObject.Augmented (ChainComplex C ℕ) where
  left := (SimplicialObject.const (ChainComplex C ℕ)).obj K
  right := K
  hom := 𝟙 _
private abbrev bicomplex := (augmentedChainBicomplexFunctor C).obj constantDiagram
private abbrev total := (augmentedChainTotalFunctor C).obj constantDiagram
private abbrev augmentation := (augmentedChainTotalAugmentation C).app constantDiagram
private abbrev inclusion : (bicomplex.X 0).X 0 ⟶ total.X 0 :=
  bicomplex.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl
private def point : (bicomplex.X 0).X 0 := (1 : k)
private def totalPoint : total.X 0 := inclusion.hom point

private lemma bicomplex_component :
    (((augmentedChainBicomplexAugmentation C).app constantDiagram).f 0).f 0 = 𝟙 V := by
  change (augmentedChainHorizontalAugmentation C constantDiagram 0).f 0 = 𝟙 V
  rw [augmentedChainHorizontalAugmentation_f_zero]
  rfl

example : ((((augmentedChainBicomplexAugmentation C).app constantDiagram).f 0).f 0).hom
    point = (1 : k) := ConcreteCategory.congr_hom bicomplex_component point

private lemma total_component : inclusion ≫ augmentation.f 0 = 𝟙 V := by
  change bicomplex.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl ≫
    (HomologicalComplex₂.totalAugmentationDownNat
      ((augmentedChainBicomplexAugmentation C).app constantDiagram)).f 0 = _
  rw [HomologicalComplex₂.ιTotal_comp_totalAugmentationDownNat_zero]
  change (augmentedChainHorizontalAugmentation C constantDiagram 0).f 0 ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (K.X 0)).hom = 𝟙 V
  rw [augmentedChainHorizontalAugmentation_f_zero, ChainComplex.single₀ObjXSelf]
  rfl

example : (augmentation.f 0).hom totalPoint = (1 : k) := by
  exact ConcreteCategory.congr_hom total_component point

private abbrev totalR := augmentedChainTotalAugmentation_retract C augmentedR
private def terminalClass : quotientDiagram.right.X 0 :=
  (((positiveProjectionNat k B ℚ).app (terminal k B)).f 0).hom
    ((1 : ℚ) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (Polynomial.X : R)))

example : (totalR.r.right.f 0).hom ((totalR.i.right.f 0).hom terminalClass) =
    terminalClass := by
  have h : totalR.i.right ≫ totalR.r.right = 𝟙 quotientDiagram.right :=
    congrArg (fun ψ : Arrow.mk ((augmentedChainTotalAugmentation C).app quotientDiagram) ⟶
      Arrow.mk ((augmentedChainTotalAugmentation C).app quotientDiagram) => ψ.right) totalR.retract
  have hn := congrArg (fun ψ : quotientDiagram.right ⟶ quotientDiagram.right => ψ.f 0) h
  exact ConcreteCategory.congr_hom hn terminalClass

end ProperCotangentAugmentedTests
