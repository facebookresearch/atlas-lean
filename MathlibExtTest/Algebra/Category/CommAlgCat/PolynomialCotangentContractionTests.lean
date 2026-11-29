/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.CommAlgCat.PolynomialCotangentComparison
import MathlibExt.Algebra.Category.CommAlgCat.PolynomialResolutionContraction
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Data.ZMod.Basic

/-!
# Polynomial cotangent contraction with lifted torsion coefficients

Use the actual free one-variable algebra over `ZMod 6`. Evaluate its variable
at `1` on a universe-one lifted coefficient module. The canonical Kähler basis
coordinate detects `d(X²)` as `2`, which is nonzero, and the scalar `3` kills it.

The polynomial cotangent augmentation is evaluated on its actual degree-zero
resolution generator. The coefficient contraction transports the independently
formed cotangent tensor through its constructed chain section; its forward map
recovers the same nonzero degree-zero class. Positive André–Quillen homology
vanishes for this actual polynomial presentation without any coefficient
flatness premise.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct Simplicial

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.PolynomialCotangentContraction

private abbrev k := ZMod 6
private abbrev A : CommAlgCat.{0} k := (CommAlgCat.free.{0, 0} k).obj (Fin 1)
private def presentation : (CommAlgCat.free.{0, 0} k).obj (Fin 1) ≅ A := Iso.refl A
private abbrev x : A := MvPolynomial.X (0 : Fin 1)
private def evaluation : A →ₐ[k] k := MvPolynomial.aeval (fun _ : Fin 1 => (1 : k))
private instance : Algebra A k := evaluation.toRingHom.toAlgebra
private abbrev M : ModuleCat.{1} A :=
  letI : Module A (ULift.{1} k) := Module.compHom _ evaluation.toRingHom
  ModuleCat.of A (ULift.{1} k)
private instance : Module A M := M.isModule
private abbrev Ω := KaehlerDifferential k A
private def oneM : M := ULift.up (1 : k)
private def differentialSquare : Ω := KaehlerDifferential.D k A (x ^ 2)
private def coordinate : Ω →ₗ[A] A := (KaehlerDifferential.mvPolynomialBasis k (Fin 1)).coord 0
private def a₂ : A := algebraMap k A (2 : k)
private def a₃ : A := algebraMap k A (3 : k)

private lemma coordinate_variable : coordinate (KaehlerDifferential.D k A x) = 1 := by
  have h := KaehlerDifferential.mvPolynomialBasis_repr_D_X k (Fin 1) (0 : Fin 1)
  exact (congrArg (fun v : Fin 1 →₀ MvPolynomial (Fin 1) k => v 0) h).trans
    Finsupp.single_eq_same

private lemma square_differential : differentialSquare =
    x • KaehlerDifferential.D k A x + x • KaehlerDifferential.D k A x :=
  (congrArg (KaehlerDifferential.D k A) (pow_two x)).trans
    ((KaehlerDifferential.D k A).leibniz x x)

private lemma coordinate_square : coordinate differentialSquare = x + x := by
  rw [square_differential, coordinate.map_add, coordinate.map_smul, coordinate_variable]
  simp only [smul_eq_mul, mul_one]

private lemma evaluation_variable : evaluation x = 1 :=
  MvPolynomial.aeval_X (fun _ : Fin 1 => (1 : k)) (0 : Fin 1)

private def detector : M ⊗[A] Ω →ₗ[A] M :=
  (TensorProduct.rid A M).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : M →ₗ[A] M) coordinate)

private lemma detector_tmul (m : M) (ω : Ω) : detector (m ⊗ₜ[A] ω) = coordinate ω • m := by
  have hmap : (TensorProduct.map (LinearMap.id : M →ₗ[A] M) coordinate)
      (m ⊗ₜ[A] ω) = m ⊗ₜ[A] coordinate ω :=
    TensorProduct.map_tmul (LinearMap.id : M →ₗ[A] M) coordinate m ω
  exact (congrArg (fun z : M ⊗[A] A => TensorProduct.rid A M z) hmap).trans
    (TensorProduct.rid_tmul (R := A) (M := M) m (coordinate ω))

private def cotangentElement : M ⊗[A] Ω := oneM ⊗ₜ[A] differentialSquare

private lemma detected_square : (detector cotangentElement).down = (2 : k) := by
  have h := congrArg ULift.down (detector_tmul oneM differentialSquare)
  have hc : (coordinate differentialSquare • oneM).down = (2 : k) := by
    change evaluation (coordinate differentialSquare) * (1 : k) = 2
    have hcoord : evaluation (coordinate differentialSquare) = (2 : k) :=
      (congrArg evaluation coordinate_square).trans
        ((map_add evaluation x x).trans
          ((congrArg₂ (fun a b : k => a + b) evaluation_variable evaluation_variable).trans
            (by decide : (1 : k) + 1 = 2)))
    exact (congrArg (fun z : k => z * (1 : k)) hcoord).trans (mul_one _)
  exact h.trans hc

private lemma cotangentElement_ne_zero : cotangentElement ≠ 0 := by
  intro h
  have hv : (2 : k) = 0 := detected_square.symm.trans
    ((congrArg (fun ω : M ⊗[A] Ω => (detector ω).down) h).trans
      (congrArg ULift.down detector.map_zero))
  exact (by decide : (2 : k) ≠ 0) hv

private lemma a₂_eq_two : a₂ = (2 : A) := map_natCast (algebraMap k A) 2
private lemma three_two : a₃ * a₂ = 0 :=
  (map_mul (algebraMap k A) (3 : k) 2).symm.trans
    ((congrArg (algebraMap k A) (by decide : (3 : k) * 2 = 0)).trans
      (map_zero (algebraMap k A)))

private lemma differential_factor :
    differentialSquare = a₂ • (x • KaehlerDifferential.D k A x) := by
  have h : differentialSquare = (2 : A) • (x • KaehlerDifferential.D k A x) := by
    simpa only [two_smul] using square_differential
  exact h.trans (congrArg (fun a : A => a • (x • KaehlerDifferential.D k A x)) a₂_eq_two).symm

private lemma three_kills_differential : a₃ • differentialSquare = 0 :=
  (congrArg (fun ω : Ω => a₃ • ω) differential_factor).trans
    ((smul_smul a₃ a₂ (x • KaehlerDifferential.D k A x)).trans
      ((congrArg (fun a : A => a • (x • KaehlerDifferential.D k A x)) three_two).trans
        (zero_smul A _)))

private lemma three_kills_tensor : a₃ • cotangentElement = 0 :=
  (TensorProduct.tmul_smul a₃ oneM differentialSquare).symm.trans
    ((congrArg (fun ω : Ω => oneM ⊗ₜ[A] ω) three_kills_differential).trans
      (TensorProduct.tmul_zero (R := A) Ω oneM))

private abbrev P : Over A := Over.mk (𝟙 A)
private abbrev generator := CommAlgCat.polynomialResolutionGenerator k A 0 (x ^ 2)
private abbrev ε₀ := (CommAlgCat.polynomialResolution k A).hom.app (op ⦋0⦌)
private def augmentationInput := CommAlgCat.cotangentTensor k A (Over.mk (ε₀ ≫ 𝟙 A)) 1 generator

private lemma generator_value : ε₀.hom generator = x ^ 2 :=
  CommAlgCat.polynomialResolution_augmentation_zero_generator k A (x ^ 2)

private def polynomialAugmentedValue : Ω := (CommAlgCat.cotangentTerminalIso k A).hom.hom
  ((CommAlgCat.polynomialCotangentAugmentationAt k A P 0).hom augmentationInput)

private lemma polynomial_augmentation_value : polynomialAugmentedValue = differentialSquare :=
  (congrArg (CommAlgCat.cotangentTerminalIso k A).hom.hom
    (CommAlgCat.polynomialCotangentAugmentationAt_tensor k A P 0 1 generator)).trans
      ((CommAlgCat.cotangentTerminalIso_unit k A (ε₀.hom generator)).trans
        (congrArg (KaehlerDifferential.D k A) generator_value))

private def kaehlerAugmentedValue : Ω :=
  ((CommAlgCat.cotangentKaehlerAugmentation k A).app (op ⦋0⦌)).hom augmentationInput

private lemma kaehler_augmentation_value : kaehlerAugmentedValue = differentialSquare :=
  (CommAlgCat.cotangentKaehlerAugmentation_tensor k A 0 1 generator).trans
    ((one_smul A _).trans (congrArg (KaehlerDifferential.D k A) generator_value))

private abbrev N : ModuleCat.{1} A := ModuleCat.of A (M ⊗[A] Ω)
private abbrev coefficientComplex := (CommAlgCat.cotangentCoefficientComplexFunctor k A).obj M
private abbrev target := (ChainComplex.single₀ (ModuleCat.{1} A)).obj N
private def contraction := CommAlgCat.polynomialCotangentCoefficientHomotopyEquiv k A
  (Fin 1) presentation M
private def targetIso : target.homology 0 ≅ N :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 N
private def targetClass : target.homology 0 := targetIso.inv.hom cotangentElement
private def sectionClass : coefficientComplex.homology 0 :=
  (HomologicalComplex.homologyMap contraction.inv 0).hom targetClass

private lemma forward_section : (HomologicalComplex.homologyMap contraction.hom 0).hom
    sectionClass = targetClass :=
  ConcreteCategory.congr_hom (contraction.toHomologyIso 0).inv_hom_id targetClass

private lemma decoded_target : targetIso.hom.hom targetClass = cotangentElement :=
  ModuleCat.hom_inv_apply targetIso cotangentElement

private lemma contraction_detected :
    (detector (targetIso.hom.hom
      ((HomologicalComplex.homologyMap contraction.hom 0).hom sectionClass))).down = (2 : k) :=
  (congrArg (fun x : target.homology 0 => (detector (targetIso.hom.hom x)).down)
    forward_section).trans ((congrArg (fun ω : N => (detector ω).down) decoded_target).trans
      detected_square)

private lemma sectionClass_ne_zero : sectionClass ≠ 0 := by
  intro h
  have hm : (HomologicalComplex.homologyMap contraction.hom 0).hom sectionClass = 0 :=
    (congrArg (HomologicalComplex.homologyMap contraction.hom 0).hom h).trans
      (HomologicalComplex.homologyMap contraction.hom 0).hom.map_zero
  have hz : targetClass = 0 := forward_section.symm.trans hm
  have ht : cotangentElement = 0 := decoded_target.symm.trans
    ((congrArg targetIso.hom.hom hz).trans targetIso.hom.hom.map_zero)
  exact cotangentElement_ne_zero ht

example : coordinate (KaehlerDifferential.D k A x) = (1 : A) := coordinate_variable

example : coordinate differentialSquare = x + x := coordinate_square

example : (detector cotangentElement).down = (2 : k) ∧ cotangentElement ≠ 0 :=
  ⟨detected_square, cotangentElement_ne_zero⟩

example : a₃ • differentialSquare = 0 := three_kills_differential

example : a₃ • cotangentElement = 0 := three_kills_tensor

example : ((CommAlgCat.polynomialComonad k).ε.app A).hom
    ((CommAlgCat.polynomialCounitSection k (Fin 1)).hom x) = x := by
  have h := ConcreteCategory.congr_hom (CommAlgCat.polynomialCounitSection_counit k (Fin 1)) x
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

example : ε₀.hom generator = x ^ 2 := generator_value

example : polynomialAugmentedValue = differentialSquare := polynomial_augmentation_value

example : kaehlerAugmentedValue = differentialSquare := kaehler_augmentation_value

example : (detector (oneM ⊗ₜ[A] polynomialAugmentedValue)).down = (2 : k) :=
  (congrArg (fun ω : Ω => (detector (oneM ⊗ₜ[A] ω)).down)
    polynomial_augmentation_value).trans detected_square

example : (detector (oneM ⊗ₜ[A] kaehlerAugmentedValue)).down = (2 : k) :=
  (congrArg (fun ω : Ω => (detector (oneM ⊗ₜ[A] ω)).down)
    kaehler_augmentation_value).trans detected_square

example : (HomologicalComplex.homologyMap contraction.hom 0).hom sectionClass = targetClass :=
  forward_section

example : (detector (targetIso.hom.hom
    ((HomologicalComplex.homologyMap contraction.hom 0).hom sectionClass))).down = (2 : k) :=
  contraction_detected

example : sectionClass ≠ 0 := sectionClass_ne_zero

example (n : ℕ) : IsZero (CommAlgCat.andreQuillenHomology k A M (n + 1)) :=
  CommAlgCat.andreQuillenHomology_isZero_of_polynomial k A (Fin 1) presentation M n

end MathlibExtTest.PolynomialCotangentContraction
