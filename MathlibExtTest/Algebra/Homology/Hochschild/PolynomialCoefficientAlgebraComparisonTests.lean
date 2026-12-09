/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.PolynomialCoefficientAlgebraComparison
import Mathlib.Algebra.MvPolynomial.PDeriv
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# Nonidentity polynomial transport through the coefficient bar and diagonal maps

For the rational one-variable polynomial algebra, substitution sends X to X² and the
coefficient map sends m to 2g(m). The coefficient-three X-word is transported through the
balanced bar map and its endpoint cancellations to 6⊗X².

A degree-one diagonal generator supplies an actual homology class. Its bar and diagonal
images agree through the exported comparison homotopy. The canonical form projection and
polynomial derivative read both images as 12X, so neither image nor the source class is zero.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.PolynomialDiagonal
open ModuleCat.Algebra.Hochschild.Symmetric

namespace MathlibExtTest.PolynomialCoefficientAlgebraComparisonValues

private abbrev A := MvPolynomial (Fin 1) ℚ
private abbrev x : A := MvPolynomial.X (0 : Fin 1)

private instance : Module Aᵐᵒᵖ A := Module.oppositeOfCommutingAction A A
private instance : SMulCommClass A Aᵐᵒᵖ A :=
  Module.oppositeOfCommutingAction_actionsComm A A
private instance : SMulCommClass ℚ Aᵐᵒᵖ A :=
  Module.oppositeOfCommutingAction_smulComm A A (R := ℚ)
private instance : IsScalarTower ℚ Aᵐᵒᵖ A :=
  Module.oppositeOfCommutingAction_isScalarTower A A (R := ℚ)
private instance : Module (MvPolynomial.PolynomialEnveloping ℚ (Fin 1))ᵐᵒᵖ A :=
  EnvelopingCoefficient.rightEnvelopingModule ℚ A A

private def g : A →ₐ[ℚ] A := MvPolynomial.aeval (fun _ : Fin 1 => x ^ 2)
private def f : A →ₗ[ℚ] A := (2 : ℚ) • g.toLinearMap

private lemma compatible (a m : A) : f (a • m) = g a • f m := by
  change (2 : ℚ) • g (a * m) = g a * ((2 : ℚ) • g m)
  rw [map_mul]
  simp only [Algebra.smul_def]
  ring

private lemma g_x : g x = x ^ 2 := MvPolynomial.aeval_X _ _

private lemma f_three : f (3 : A) = (6 : A) := by
  calc
    f (3 : A) = (2 : ℚ) • (3 : A) :=
      congrArg (fun a : A => (2 : ℚ) • a) (map_ofNat g 3)
    _ = (6 : A) := by norm_num [Algebra.smul_def]

private abbrev rawWord : A ⊗[ℚ] TensorPower ℚ 1 A :=
  (3 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => x)

private abbrev barMap := polynomialCoefficientBarAlgebraMap ℚ g f compatible
private abbrev barIso := AdjacentBar.coefficientTensorChainIso ℚ A A
private abbrev coefficientMap := Symmetric.originalAlgebraCoefficientChainMap ℚ g f compatible
private abbrev barTransport := barIso.inv ≫ barMap ≫ barIso.hom

private abbrev barReadback : A ⊗[ℚ] TensorPower ℚ 1 A :=
  (barIso.hom.f 1).hom ((barMap.f 1).hom ((barIso.inv.f 1).hom rawWord))

private lemma bar_value :
    barReadback = (6 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => x ^ 2) := by
  simpa only [barReadback, rawWord, f_three, g_x] using
    polynomialCoefficientBarAlgebraMap_inverse_word ℚ g f compatible 1 (3 : A)
      (fun _ : Fin 1 => x)

private lemma bar_transport_eq : barTransport = coefficientMap := by
  have h := polynomialCoefficientBarAlgebraMap_cancellation ℚ g f compatible
  change barIso.inv ≫ (barMap ≫ barIso.hom) = coefficientMap
  rw [h, Iso.inv_hom_id_assoc]

private abbrev K := symmetricCoefficientComplex ℚ (Fin 1) A
private abbrev C := Symmetric.chainComplex ℚ A A
private abbrev F := coefficientDifferentialFormComplex ℚ A A
private abbrev zeroK := symmetricCoefficientComplex_d_eq_zero ℚ (Fin 1) A
private abbrev zeroF := coefficientDifferentialFormComplex_d_eq_zero ℚ A A
private abbrev anti : K ⟶ C := polynomialAntisymmetricCoefficientMap ℚ (Fin 1) A

private def diagonalWord : K.X 1 :=
  (coefficientFreeExteriorEquiv ℚ (Fin 1) A 1).symm
    ((3 : A) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ 1
      (fun _ : Fin 1 => Finsupp.single (0 : Fin 1) (1 : ℚ)))

private lemma antisymmetric_word : (anti.f 1).hom diagonalWord = rawWord := by
  have h := polynomialAntisymmetricCoefficientMap_free_basis ℚ (Fin 1) A 1 (3 : A)
    (fun _ : Fin 1 => (0 : Fin 1))
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_singleton]
    exact ⟨fun _ => by ext i; exact Subsingleton.elim _ _, fun _ => trivial⟩
  rw [hu, Finset.sum_singleton] at h
  simpa only [anti, diagonalWord, rawWord, Equiv.Perm.sign_one, Units.val_one,
    one_smul] using h

private abbrev left : K ⟶ C := anti ≫ barTransport
private abbrev right : K ⟶ C :=
  polynomialCoefficientDiagonalAlgebraMap ℚ g f compatible ≫ anti
private abbrev classMap := HomologicalComplex.zeroDifferentialClassMap K 1 zeroK
private abbrev sourceClass : K.homology 1 := classMap.hom diagonalWord
private abbrev leftImage : C.homology 1 :=
  (HomologicalComplex.homologyMap left 1).hom sourceClass
private abbrev rightImage : C.homology 1 :=
  (HomologicalComplex.homologyMap right 1).hom sourceClass

private lemma left_eq : left = anti ≫ coefficientMap :=
  congrArg (fun t : C ⟶ C => anti ≫ t) bar_transport_eq

private lemma images_eq : leftImage = rightImage := by
  have h :=
    (polynomialAntisymmetricCoefficientMap_algebraHomotopy ℚ g f compatible).homologyMap_eq 1
  change (HomologicalComplex.homologyMap left 1).hom sourceClass =
    (HomologicalComplex.homologyMap right 1).hom sourceClass
  rw [left_eq]
  exact congrArg (fun t : K.homology 1 ⟶ C.homology 1 => t.hom sourceClass) h

private abbrev β : C ⟶ F := coefficientDifferentialFormChainMap ℚ A A
private abbrev formMap := coefficientDifferentialFormHomologyMap ℚ A A 1

private lemma left_form_naturality :
    formMap.hom leftImage = ((left ≫ β).f 1).hom diagonalWord := by
  let a := HomologicalComplex.homologyMap left 1
  let b := HomologicalComplex.homologyMap β 1
  let t := (HomologicalComplex.zeroDifferentialHomologyIso F 1 zeroF).hom
  let u := (HomologicalComplex.zeroDifferentialHomologyIso K 1 zeroK).hom
  have hn : HomologicalComplex.homologyMap (left ≫ β) 1 ≫ t = u ≫ (left ≫ β).f 1 :=
    HomologicalComplex.zeroDifferentialHomologyIso_naturality (left ≫ β) 1 zeroK zeroF
  have hc : classMap ≫ u = 𝟙 (K.X 1) :=
    HomologicalComplex.zeroDifferentialClassMap_homologyIso K 1 zeroK
  have hm : classMap ≫ a ≫ (b ≫ t) = (left ≫ β).f 1 := by
    calc
      _ = classMap ≫ ((a ≫ b) ≫ t) := by simp only [Category.assoc]
      _ = classMap ≫ (HomologicalComplex.homologyMap (left ≫ β) 1 ≫ t) := by
        rw [HomologicalComplex.homologyMap_comp]
      _ = classMap ≫ (u ≫ (left ≫ β).f 1) := congrArg (fun v => classMap ≫ v) hn
      _ = (classMap ≫ u) ≫ (left ≫ β).f 1 := (Category.assoc _ _ _).symm
      _ = (left ≫ β).f 1 := by rw [hc, Category.id_comp]
  have h := congrArg (fun t : K.X 1 ⟶ F.X 1 => t.hom diagonalWord) hm
  simpa only [a, b, t, formMap, coefficientDifferentialFormHomologyMap,
    leftImage, sourceClass, ModuleCat.hom_comp, LinearMap.comp_apply] using h

private lemma left_form :
    formMap.hom leftImage = ULift.up ((6 : A) ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ : Fin 1 => KaehlerDifferential.D ℚ A (x ^ 2))) := by
  have hm : (coefficientMap.f 1).hom rawWord =
      (6 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => x ^ 2) := by
    simpa only [coefficientMap, rawWord, f_three, g_x] using
      Symmetric.originalAlgebraCoefficientChainMap_tprod ℚ g f compatible 1 (3 : A)
        (fun _ : Fin 1 => x)
  have hβ : (β.f 1).hom
      ((6 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => x ^ 2)) =
        ULift.up ((6 : A) ⊗ₜ[A] exteriorPower.ιMulti A 1
          (fun _ : Fin 1 => KaehlerDifferential.D ℚ A (x ^ 2))) :=
    coefficientDifferentialFormChainMap_tprod ℚ A A 1 (6 : A)
      (fun _ : Fin 1 => x ^ 2)
  rw [left_form_naturality, left_eq]
  change (β.f 1).hom ((coefficientMap.f 1).hom ((anti.f 1).hom diagonalWord)) = _
  exact (congrArg (β.f 1).hom
    ((congrArg (coefficientMap.f 1).hom antisymmetric_word).trans hm)).trans hβ

private abbrev D : Derivation ℚ A A := MvPolynomial.pderiv (0 : Fin 1)
private def read : A ⊗[A] (⋀[A]^1 (KaehlerDifferential ℚ A)) →ₗ[A] A :=
  D.liftKaehlerDifferential.comp
    ((exteriorPower.oneEquiv A (KaehlerDifferential ℚ A)).toLinearMap.comp
      (TensorProduct.lid A (⋀[A]^1 (KaehlerDifferential ℚ A))).toLinearMap)

private lemma read_word (m a : A) :
    read (m ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ : Fin 1 => KaehlerDifferential.D ℚ A a)) = m * D a := by
  change D.liftKaehlerDifferential
    ((exteriorPower.oneEquiv A (KaehlerDifferential ℚ A)).toLinearMap
      ((TensorProduct.lid A (⋀[A]^1 (KaehlerDifferential ℚ A))).toLinearMap
        (m ⊗ₜ[A] exteriorPower.ιMulti A 1
          (fun _ : Fin 1 => KaehlerDifferential.D ℚ A a)))) = _
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
    exteriorPower.oneEquiv_ιMulti, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

private lemma derivative_square : D (x ^ 2) = (2 : A) * x := by
  have hx : D x = (1 : A) := by simp [D, x, MvPolynomial.pderiv_X]
  rw [pow_two, Derivation.leibniz]
  simp only [hx, smul_eq_mul, mul_one]
  ring

private abbrev readHomology (c : C.homology 1) : A := read (formMap.hom c).down

private lemma left_read : readHomology leftImage = (12 : A) * x := by
  change read (formMap.hom leftImage).down = _
  rw [left_form]
  change read ((6 : A) ⊗ₜ[A] exteriorPower.ιMulti A 1
    (fun _ : Fin 1 => KaehlerDifferential.D ℚ A (x ^ 2))) = _
  rw [read_word, derivative_square]
  ring

private lemma read_zero : readHomology 0 = 0 := by
  simp only [readHomology, map_zero]

private lemma twelve_x_ne_zero : (12 : A) * x ≠ 0 := by
  intro h
  have hv := congrArg (MvPolynomial.aeval (fun _ : Fin 1 => (1 : ℚ))) h
  norm_num [x] at hv

private lemma left_nonzero : leftImage ≠ 0 := by
  intro h
  have hv := congrArg readHomology h
  rw [left_read, read_zero] at hv
  exact twelve_x_ne_zero hv

example : g x = x ^ 2 ∧ f (3 : A) = (6 : A) := ⟨g_x, f_three⟩

example : g ≠ AlgHom.id ℚ A := by
  intro h
  have hx := congrArg (fun t : A →ₐ[ℚ] A => t x) h
  rw [g_x] at hx
  change x ^ 2 = x at hx
  have hv := congrArg (MvPolynomial.aeval (fun _ : Fin 1 => (2 : ℚ))) hx
  norm_num [x] at hv

example : barReadback = (6 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
    (fun _ : Fin 1 => x ^ 2) := bar_value

example : barTransport = coefficientMap := bar_transport_eq

example : leftImage = rightImage ∧ readHomology leftImage = (12 : A) * x ∧
    readHomology rightImage = (12 : A) * x ∧ leftImage ≠ 0 ∧ rightImage ≠ 0 := by
  refine ⟨images_eq, left_read, ?_, left_nonzero, ?_⟩
  · rw [← images_eq]
    exact left_read
  · rw [← images_eq]
    exact left_nonzero

example : sourceClass ≠ 0 := by
  intro h
  apply left_nonzero
  change (HomologicalComplex.homologyMap left 1).hom sourceClass = 0
  rw [h, map_zero]

end MathlibExtTest.PolynomialCoefficientAlgebraComparisonValues
