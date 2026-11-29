/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.CotangentHigherForms
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentWeightZeroCoefficients
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Determinant
public meta import Mathlib.Tactic.FinCases

/-!
# Two-variable cotangent forms and lifted weight-zero coefficients

Over `ZMod 6`, augment both polynomial variables to `1` and square only the first variable.
The determinant in the native polynomial differential basis detects `dX ∧ dY` as `1`, the
exchanged form as `−1`, and its image as `2`. The image is nonzero but multiplication by `3`
kills it.

The weight-zero coefficient has carrier `ULift.{1} (ZMod 6)`. Its degree-zero class comes from
the actual constant extra-degeneracy section and the Dold–Kan retraction. The public homology
comparison evaluates coefficient doubling as `2`, so the induced homology map is nonidentity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology CommAlgCat
open scoped TensorProduct Simplicial

namespace CotangentWeightsAndFormsTests

private abbrev k := ZMod 6
private abbrev A : CommAlgCat.{0} k := CommAlgCat.of k k
private abbrev S := MvPolynomial (Fin 2) k

private def augment : S →ₐ[k] k := MvPolynomial.aeval (fun _ => 1)
private abbrev P : Over A := Over.mk (CommAlgCat.ofHom augment)

private instance polynomialCoefficientAlgebra : Algebra S k := augment.toRingHom.toAlgebra
private instance polynomialCoefficientTower : IsScalarTower k S k :=
  IsScalarTower.of_algHom augment

private def squareX : P ⟶ P := Over.homMk
  (CommAlgCat.ofHom (MvPolynomial.aeval
    (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X i))) (by
      apply CommAlgCat.hom_ext
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [augment])

private def differentialBasis : Module.Basis (Fin 2) A (cotangent k A P) :=
  (KaehlerDifferential.mvPolynomialBasis k (Fin 2)).baseChange A

private lemma differentialBasis_X (i : Fin 2) :
    differentialBasis i = cotangentTensor k A P 1 (MvPolynomial.X i) := by
  change (KaehlerDifferential.mvPolynomialBasis k (Fin 2)).baseChange A i = _
  rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  rfl

private lemma differential_coordinate (p : S) (i : Fin 2) :
    differentialBasis.repr (cotangentTensor k A P 1 p) i =
      augment (MvPolynomial.pderiv i p) := by
  change ((KaehlerDifferential.mvPolynomialBasis k (Fin 2)).baseChange A).repr
    ((1 : k) ⊗ₜ[S] KaehlerDifferential.D k S p) i = _
  rw [Module.Basis.baseChange_repr_tmul,
    KaehlerDifferential.mvPolynomialBasis_repr_apply]
  change augment (MvPolynomial.pderiv i p) * 1 = _
  exact mul_one _

private lemma squared_differential :
    cotangentTensor k A P 1 (MvPolynomial.X (0 : Fin 2) ^ 2) =
      (2 : k) • cotangentTensor k A P 1 (MvPolynomial.X 0) := by
  apply differentialBasis.repr.injective
  ext i
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, differential_coordinate,
    differential_coordinate]
  fin_cases i <;> simp [MvPolynomial.pderiv_pow, augment]

private def form : cotangentHigherLevel k A 2 P :=
  cotangentHigherTensor k A 1 P 1 MvPolynomial.X

private def exchangedForm : cotangentHigherLevel k A 2 P :=
  cotangentHigherTensor k A 1 P 1
    (fun i : Fin 2 => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0)

private def determinantDetector : cotangentHigherLevel k A 2 P →ₗ[A] A :=
  (exteriorPower.alternatingMapLinearEquiv differentialBasis.det).comp
    (cotangentHigherExteriorIso k A 2 P).hom.hom

private lemma detector_tensor (p : Fin 2 → S) :
    determinantDetector (cotangentHigherTensor k A 1 P 1 p) =
      differentialBasis.det (fun i => cotangentTensor k A P 1 (p i)) := by
  change exteriorPower.alternatingMapLinearEquiv differentialBasis.det
    ((cotangentHigherExteriorIso k A 2 P).hom.hom _) = _
  rw [cotangentHigherExteriorIso_tensor, one_smul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma form_value : determinantDetector form = 1 := by
  rw [form, detector_tensor]
  have hv : (fun i : Fin 2 => cotangentTensor k A P 1 (MvPolynomial.X i)) =
      differentialBasis := by
    funext i
    exact (differentialBasis_X i).symm
  rw [hv]
  exact differentialBasis.det_self

private lemma exchanged_value : determinantDetector exchangedForm = -1 := by
  rw [exchangedForm, detector_tensor, Module.Basis.det_apply, Matrix.det_fin_two]
  change differentialBasis.repr (cotangentTensor k A P 1 (MvPolynomial.X 1)) 0 *
      differentialBasis.repr (cotangentTensor k A P 1 (MvPolynomial.X 0)) 1 -
    differentialBasis.repr (cotangentTensor k A P 1 (MvPolynomial.X 0)) 0 *
      differentialBasis.repr (cotangentTensor k A P 1 (MvPolynomial.X 1)) 1 = -1
  rw [← differentialBasis_X 0, ← differentialBasis_X 1]
  simp

private lemma square_form : (cotangentHigherMap k A 2 squareX).hom form = (2 : k) • form := by
  let e := cotangentHigherExteriorIso k A 2 P
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  change e.hom.hom ((cotangentHigherMap k A 2 squareX).hom form) =
    e.hom.hom ((2 : k) • form)
  rw [form, cotangentHigherMap_tensor, e.hom.hom.map_smul]
  change (cotangentHigherExteriorIso k A 2 P).hom.hom
      (cotangentHigherTensor k A 1 P 1 (fun i => squareX.left.hom (MvPolynomial.X i))) =
    (2 : k) • (cotangentHigherExteriorIso k A 2 P).hom.hom
      (cotangentHigherTensor k A 1 P 1 MvPolynomial.X)
  let v : Fin 2 → cotangent k A P := fun i => cotangentTensor k A P 1 (MvPolynomial.X i)
  have hv : (fun i : Fin 2 => cotangentTensor k A P 1
      (squareX.left.hom (MvPolynomial.X i))) = Function.update v 0 ((2 : k) • v 0) := by
    funext i
    fin_cases i
    · have hx : squareX.left.hom (MvPolynomial.X (0 : Fin 2)) =
          (MvPolynomial.X (0 : Fin 2) : S) ^ 2 := by
        change (MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X i))
            (MvPolynomial.X 0) = _
        rw [MvPolynomial.aeval_X]
        rfl
      change cotangentTensor k A P 1 (squareX.left.hom (MvPolynomial.X 0)) =
        (2 : k) • cotangentTensor k A P 1 (MvPolynomial.X 0)
      exact (congrArg (cotangentTensor k A P 1) hx).trans squared_differential
    · have hy : squareX.left.hom (MvPolynomial.X (1 : Fin 2)) =
          (MvPolynomial.X (1 : Fin 2) : S) := by
        change (MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X i))
            (MvPolynomial.X 1) = _
        rw [MvPolynomial.aeval_X]
        rfl
      change cotangentTensor k A P 1 (squareX.left.hom (MvPolynomial.X 1)) =
        cotangentTensor k A P 1 (MvPolynomial.X 1)
      exact congrArg (cotangentTensor k A P 1) hy
  have hSource : (cotangentHigherExteriorIso k A 2 P).hom.hom
      (cotangentHigherTensor k A 1 P 1
        (fun i => squareX.left.hom (MvPolynomial.X i))) =
      exteriorPower.ιMulti A 2
        (fun i => cotangentTensor k A P 1 (squareX.left.hom (MvPolynomial.X i))) :=
    (cotangentHigherExteriorIso_tensor k A 1 P 1 _).trans (one_smul A _)
  have hTarget : (cotangentHigherExteriorIso k A 2 P).hom.hom
      (cotangentHigherTensor k A 1 P 1 MvPolynomial.X) = exteriorPower.ιMulti A 2 v :=
    (cotangentHigherExteriorIso_tensor k A 1 P 1 _).trans (one_smul A _)
  have hWedge : exteriorPower.ιMulti A 2
      (fun i => cotangentTensor k A P 1 (squareX.left.hom (MvPolynomial.X i))) =
      (2 : k) • exteriorPower.ιMulti A 2 v := by
    rw [hv, (exteriorPower.ιMulti A 2).map_update_smul, Function.update_eq_self]
  exact hSource.trans (hWedge.trans (congrArg (fun z => (2 : k) • z) hTarget.symm))

/-- The native two-variable Kähler basis survives coefficient base change. -/
example (i : Fin 2) :
    differentialBasis i = cotangentTensor k A P 1 (MvPolynomial.X i) :=
  differentialBasis_X i

/-- The actual ordered exterior form has determinant coordinate one. -/
example : determinantDetector form = 1 := form_value

/-- Exchanging the differential factors changes the coordinate to minus one. -/
example : determinantDetector exchangedForm = -1 := exchanged_value

/-- The sign change distinguishes two nonzero forms in characteristic six. -/
example : form ≠ 0 ∧ exchangedForm ≠ form := by
  constructor
  · intro h
    have hx := form_value
    rw [h, map_zero] at hx
    exact (by decide : (0 : k) ≠ 1) hx
  · intro h
    have hx : (-1 : k) = 1 := exchanged_value.symm.trans
      ((congrArg determinantDetector h).trans form_value)
    exact (by decide : (-1 : k) ≠ 1) hx

/-- Squaring the first variable doubles the actual exterior form, not just its detector. -/
example : (cotangentHigherMap k A 2 squareX).hom form = (2 : k) • form := square_form

/-- The doubled form has nonzero coordinate two and is killed by coefficient three. -/
example : determinantDetector ((cotangentHigherMap k A 2 squareX).hom form) = 2 ∧
    (cotangentHigherMap k A 2 squareX).hom form ≠ 0 ∧
      (3 : k) • (cotangentHigherMap k A 2 squareX).hom form = 0 := by
  have hv : determinantDetector ((cotangentHigherMap k A 2 squareX).hom form) = 2 := by
    rw [square_form, determinantDetector.map_smul, form_value]
    exact mul_one _
  refine ⟨hv, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at hv
    exact (by decide : (0 : k) ≠ 2) hv
  · rw [square_form, smul_smul]
    rw [show (3 : k) * 2 = 0 by decide, zero_smul]

private abbrev M : ModuleCat.{1} A := ModuleCat.of A (ULift.{1} k)
private abbrev liftCoefficient := cotangentWeightZeroCoefficientLift.{0, 0, 1} k A
private abbrev L : ModuleCat.{1} A := liftCoefficient.obj M
private def liftedOne : L := ULift.up (ULift.up (1 : k))
private def doubleCoefficient : M ⟶ M :=
  ModuleCat.ofHom ((2 : k) • (LinearMap.id : M →ₗ[A] M))

private def constantPolynomialResolution :
    Over ((SimplicialObject.const (CommAlgCat.{0} k)).obj A) :=
  Over.mk ((SimplicialObject.const (CommAlgCat.{0} k)).map (CommAlgCat.ofHom augment))

private abbrev tensorComplex :=
  (cotangentWeightZeroTensorComplexFunctor k A constantPolynomialResolution).obj M
private abbrev normalizedConstant := (cotangentWeightZeroCoefficientComplexFunctor k A).obj L
private abbrev tensorComparison : tensorComplex ≅ normalizedConstant :=
  cotangentWeightZeroTensorComplexIso k A constantPolynomialResolution M
private abbrev constantContraction := cotangentWeightZeroCoefficientHomotopyEquiv k A L

private def contraction :
    HomotopyEquiv tensorComplex ((ChainComplex.single₀ (ModuleCat.{1} A)).obj L) :=
  (HomotopyEquiv.ofIso tensorComparison).trans constantContraction

private abbrev singleH0 :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 L
private abbrev homologyFunctor :=
  cotangentWeightZeroTensorHomologyFunctor k A constantPolynomialResolution 0
private abbrev homologyComparison :=
  cotangentWeightZeroTensorHomologyZeroNatIso k A constantPolynomialResolution

-- The class is obtained by a chain section, not by taking the inverse of the tested comparison.
private def unitClass : homologyFunctor.obj M :=
  (HomologicalComplex.homologyMap contraction.inv 0).hom (singleH0.inv.hom liftedOne)

private lemma comparison_forward : homologyComparison.hom.app M =
    HomologicalComplex.homologyMap contraction.hom 0 ≫ singleH0.hom := by
  change (HomologicalComplex.homologyMap tensorComparison.hom 0 ≫
      (HomologicalComplex.homologyMap constantContraction.hom 0 ≫ singleH0.hom)) ≫ 𝟙 _ =
    HomologicalComplex.homologyMap (tensorComparison.hom ≫ constantContraction.hom) 0 ≫
      singleH0.hom
  rw [HomologicalComplex.homologyMap_comp]
  simp only [Category.comp_id, Category.assoc]

private lemma unitClass_value : (homologyComparison.hom.app M).hom unitClass = liftedOne := by
  rw [comparison_forward]
  change singleH0.hom.hom ((contraction.toHomologyIso 0).hom.hom
    ((contraction.toHomologyIso 0).inv.hom (singleH0.inv.hom liftedOne))) = liftedOne
  rw [ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply]

private lemma lifted_double (m : M) :
    (liftCoefficient.map doubleCoefficient).hom (ULift.up m) =
      ULift.up (doubleCoefficient.hom m) := rfl

private lemma doubled_class_value :
    ((homologyComparison.hom.app M).hom
      ((homologyFunctor.map doubleCoefficient).hom unitClass)).down.down = (2 : k) := by
  have hn := congrArg (fun f => f.hom unitClass)
    (homologyComparison.hom.naturality doubleCoefficient)
  change (homologyComparison.hom.app M).hom
      ((homologyFunctor.map doubleCoefficient).hom unitClass) =
    (liftCoefficient.map doubleCoefficient).hom
      ((homologyComparison.hom.app M).hom unitClass) at hn
  rw [hn, unitClass_value]
  change ((liftCoefficient.map doubleCoefficient).hom (ULift.up (ULift.up (1 : k)))).down.down = 2
  rw [lifted_double]
  change (2 : k) * 1 = 2
  exact mul_one _

/-- The actual terminal extra-degeneracy homotopy has a nonzero degree-zero component. -/
example : ((SimplicialObject.Augmented.constantRightExtraDegeneracy L).homotopy.hom 0 1).hom
    liftedOne = liftedOne := by
  rw [SimplicialObject.Augmented.RightExtraDegeneracy.homotopy_hom_succ]
  change ((1 : ℤ) • (𝟙 L : L ⟶ L)).hom liftedOne = liftedOne
  rw [one_smul]
  rfl

/-- The section-created tensor homology class has coefficient value one in the lifted world. -/
example : ((homologyComparison.hom.app M).hom unitClass).down.down = (1 : k) := by
  rw [unitClass_value]
  rfl

/-- Coefficient doubling gives a nonzero value two through the actual weight-zero H₀ map. -/
example : ((homologyComparison.hom.app M).hom
    ((homologyFunctor.map doubleCoefficient).hom unitClass)).down.down = (2 : k) ∧
      (homologyFunctor.map doubleCoefficient).hom unitClass ≠ 0 := by
  refine ⟨doubled_class_value, ?_⟩
  intro h
  have hv := doubled_class_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : k) ≠ 2) hv

/-- The coefficient doubling map is nonidentity already on degree-zero weight-zero homology. -/
example : homologyFunctor.map doubleCoefficient ≠ 𝟙 (homologyFunctor.obj M) := by
  intro h
  have hv := doubled_class_value
  rw [h] at hv
  change ((homologyComparison.hom.app M).hom unitClass).down.down = (2 : k) at hv
  rw [unitClass_value] at hv
  exact (by decide : (1 : k) ≠ 2) hv

end CotangentWeightsAndFormsTests

end
