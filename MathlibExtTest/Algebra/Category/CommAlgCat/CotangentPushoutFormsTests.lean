/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.CotangentPushout.HigherForms
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentPushout.Adjunction
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentProjective
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.LinearAlgebra.Determinant
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.Module

/-!
# Integer polynomial cotangent forms after reduction modulo six

Keep `B = ZMod 6 ⊗[ℤ] ℤ` and the pushed-out source `ZMod 6 ⊗[ℤ] ℤ[X,Y]` explicit.
The target detector comes from the native polynomial presentation and Kähler basis, independently
of the cotangent-pushout comparison. Ordered, exchanged and doubled forms have values `1`, `−1`
and `2`. Squaring `X` preserves the augmentation and gives a nonidentity form-map square.

The scalar-extension adjunction is tested on the genuine algebra evaluation `X ↦ 2, Y ↦ 1`.
No flatness or comparison-isomorphism hypothesis is supplied. A native lift of the form detector
also tests an independently sized coefficient carrier.
-/

@[expose] public section
noncomputable section

open CategoryTheory CommAlgCat CommAlgCat.CotangentPushout
open scoped TensorProduct

namespace CotangentPushoutFormsTests

private abbrev K := ZMod 6
private abbrev A : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ
private abbrev S := MvPolynomial (Fin 2) ℤ
private def augment : S →ₐ[ℤ] ℤ := MvPolynomial.aeval (fun _ => 1)
private abbrev P : Over A := Over.mk (CommAlgCat.ofHom augment)
private abbrev B : CommAlgCat.{0} K := target ℤ K A
private abbrev Q : Over B := (overFunctor ℤ K A).obj P
private abbrev E := moduleFunctor ℤ K A

attribute [local instance] Algebra.TensorProduct.rightAlgebra
private instance sourcePoint : Algebra S ℤ := augment.toRingHom.toAlgebra
private instance sourceTower : IsScalarTower ℤ S ℤ := IsScalarTower.of_algHom augment
private instance targetPoint : Algebra Q.left B := cotangentAlgebra K B Q
private instance targetTower : IsScalarTower K Q.left B := cotangentScalarTower K B Q

private def evaluateB : B →ₐ[K] K :=
  Algebra.TensorProduct.liftEquiv ℤ K ℤ K (Algebra.ofId ℤ K)
private def j (p : S) : Q.left := algebraUnit ℤ K P.left p
private def x : Fin 2 → S := MvPolynomial.X
private def y : Fin 2 → S :=
  fun i => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0

private def presentation : (free K).obj (Fin 2) ≅ Q.left :=
  CommAlgCat.isoMk (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 2) ℤ K).symm
private abbrev Qp := polynomialPresentationOver K B Q (Fin 2) presentation
private instance presentationPoint : Algebra (MvPolynomial (Fin 2) K) B :=
  (presentation.hom ≫ Q.hom).hom.toRingHom.toAlgebra
private instance presentationTower : IsScalarTower K (MvPolynomial (Fin 2) K) B :=
  IsScalarTower.of_algHom (presentation.hom ≫ Q.hom).hom
private def toQ : Qp ≅ Q := Over.isoMk presentation rfl
private def basis : Module.Basis (Fin 2) B (cotangent K B Q) :=
  (polynomialCotangentBasis K B Q (Fin 2) presentation).map
    (((cotangentFunctor K B).mapIso toQ).toLinearEquiv)

private lemma basis_X (i : Fin 2) :
    basis i = cotangentTensor K B Q 1 (j (MvPolynomial.X i)) := by
  rw [basis, Module.Basis.map_apply]
  change (cotangentMap K B toQ.hom).hom
    ((KaehlerDifferential.mvPolynomialBasis K (Fin 2)).baseChange B i) = _
  rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  change (cotangentMap K B toQ.hom).hom
    (cotangentTensor K B Qp 1 (MvPolynomial.X i)) = _
  rw [cotangentMap_tensor]
  exact congrArg (fun p : Q.left => cotangentTensor K B Q 1 p)
    (MvPolynomial.algebraTensorAlgEquiv_symm_X ℤ K i)

private def detector : cotangentHigherLevel K B 2 Q →ₗ[K] K :=
  evaluateB.toLinearMap.comp
    (((exteriorPower.alternatingMapLinearEquiv basis.det).comp
      (cotangentHigherExteriorIso K B 2 Q).hom.hom).restrictScalars K)
private def liftedDetector : cotangentHigherLevel K B 2 Q →ₗ[K] ULift.{1} K :=
  (ULift.moduleEquiv : ULift.{1} K ≃ₗ[K] K).symm.toLinearMap.comp detector
private def output (b : B) (p : Fin 2 → S) :=
  cotangentHigherTensor K B 1 Q b (fun i => j (p i))
private def input (a : ℤ) (p : Fin 2 → S) :
    E.obj (cotangentHigherLevel ℤ A 2 P) :=
  (1 : B) ⊗ₜ[A] cotangentHigherTensor ℤ A 1 P a p
private abbrev e := higherIso ℤ K A 2 P

private lemma detector_tensor (b : B) (p : Fin 2 → Q.left) :
    detector (cotangentHigherTensor K B 1 Q b p) =
      evaluateB b * evaluateB (basis.det (fun i => cotangentTensor K B Q 1 (p i))) := by
  change evaluateB (exteriorPower.alternatingMapLinearEquiv basis.det
    ((cotangentHigherExteriorIso K B 2 Q).hom.hom _)) = _
  rw [cotangentHigherExteriorIso_tensor, map_smul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change evaluateB (b * basis.det (fun i => cotangentTensor K B Q 1 (p i))) = _
  exact evaluateB.map_mul _ _
private lemma ordered_value (b : B) : detector (output b x) = evaluateB b := by
  rw [output, detector_tensor]
  have hb : (fun i : Fin 2 => cotangentTensor K B Q 1 (j (x i))) = basis := by
    funext i
    exact (basis_X i).symm
  rw [hb, Module.Basis.det_self, map_one, mul_one]
private lemma exchanged_value : detector (output 1 y) = -1 := by
  rw [output, detector_tensor, Module.Basis.det_apply, Matrix.det_fin_two]
  change evaluateB (1 : B) * evaluateB
    (basis.repr (cotangentTensor K B Q 1 (j (MvPolynomial.X 1))) 0 *
      basis.repr (cotangentTensor K B Q 1 (j (MvPolynomial.X 0))) 1 -
    basis.repr (cotangentTensor K B Q 1 (j (MvPolynomial.X 0))) 0 *
      basis.repr (cotangentTensor K B Q 1 (j (MvPolynomial.X 1))) 1) = -1
  rw [← basis_X 0, ← basis_X 1]
  simp
private lemma image_value (a : ℤ) : detector (e.hom.hom (input a x)) = (a : K) := by
  rw [input, higherIso_tensor]
  change detector (output ((1 : B) * algebraMap A B a) x) = _
  rw [one_mul, ordered_value]
  change evaluateB ((1 : K) ⊗ₜ[ℤ] a) = (a : K)
  rw [Algebra.TensorProduct.liftEquiv_tmul]
  change (1 : K) * (a : K) = (a : K)
  exact one_mul _

private def squareX : S →ₐ[ℤ] S := MvPolynomial.aeval
  (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X i)
private def squareOver : P ⟶ P := Over.homMk (CommAlgCat.ofHom squareX) (by
  apply CommAlgCat.hom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [augment, squareX])
private abbrev squareQ : Q ⟶ Q := (overFunctor ℤ K A).map squareOver
private lemma square_j (i : Fin 2) : squareQ.left.hom (j (x i)) = j (squareX (x i)) :=
  AlgHom.congr_fun (algebraUnit_naturality ℤ K (CommAlgCat.ofHom squareX)) (x i)
private lemma augmented_X : algebraMap Q.left B (j (MvPolynomial.X 0)) = 1 := by
  change Q.hom.hom (j (MvPolynomial.X 0)) = 1
  rw [j, algebraUnit_augmentation]
  have hx : P.hom.hom (MvPolynomial.X (0 : Fin 2)) = 1 := by simp [augment]
  rw [hx, map_one]
private lemma squared_differential :
    cotangentTensor K B Q 1 (j (MvPolynomial.X 0) ^ 2) =
      (2 : B) • cotangentTensor K B Q 1 (j (MvPolynomial.X 0)) := by
  let p := j (MvPolynomial.X 0)
  have hd : KaehlerDifferential.D K Q.left (p ^ 2) =
      p • KaehlerDifferential.D K Q.left p + p • KaehlerDifferential.D K Q.left p := by
    simpa only [pow_two] using (KaehlerDifferential.D K Q.left).leibniz p p
  have hterm : (1 : B) ⊗ₜ[Q.left] (p • KaehlerDifferential.D K Q.left p) =
      (1 : B) ⊗ₜ[Q.left] KaehlerDifferential.D K Q.left p := by
    rw [← TensorProduct.smul_tmul]
    change (algebraMap Q.left B p * 1) ⊗ₜ[Q.left] _ = _
    rw [augmented_X, one_mul]
  change (1 : B) ⊗ₜ[Q.left] KaehlerDifferential.D K Q.left (p ^ 2) = _
  rw [hd, TensorProduct.tmul_add, hterm]
  exact (two_smul B (cotangentTensor K B Q 1 p)).symm
private lemma square_value :
    detector ((cotangentHigherMap K B 2 squareQ).hom (output 1 x)) = 2 := by
  rw [output, cotangentHigherMap_tensor, detector_tensor]
  have hv : (fun i : Fin 2 => cotangentTensor K B Q 1 (squareQ.left.hom (j (x i)))) =
      Function.update (fun i => basis i) 0 ((2 : B) • basis 0) := by
    funext i
    rw [square_j]
    fin_cases i
    · rw [show squareX (x 0) = MvPolynomial.X 0 ^ 2 by simp [squareX, x]]
      have hpow : j (MvPolynomial.X 0 ^ 2) = j (MvPolynomial.X 0) ^ 2 :=
        (algebraUnit ℤ K P.left).map_pow _ _
      rw [hpow, squared_differential, ← basis_X 0]
      simp
    · rw [show squareX (x 1) = MvPolynomial.X 1 by simp [squareX, x], ← basis_X 1]
      simp
  rw [hv, basis.det.map_update_smul, Function.update_eq_self, Module.Basis.det_self]
  simp

private abbrev Kobj : CommAlgCat.{0} K := CommAlgCat.of K K
private def evalTwo : S →ₐ[ℤ] K :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 2 else 1)
private def tensorEval : (algebraFunctor ℤ K).obj P.left ⟶ Kobj :=
  CommAlgCat.ofHom (Algebra.TensorProduct.liftEquiv ℤ K S K evalTwo)
private lemma adjoint_value (p : S) :
    ((homEquiv ℤ K P.left Kobj) tensorEval).hom p = evalTwo p := by
  have h := Adjunction.homEquiv_ofNatIsoLeft_apply
    (CommAlgCat.extendRestrictScalarsAdj.{0, 0, 0} (algebraMap ℤ K))
    (eqToIso (CommAlgCat.extendScalars_algebraMap.{0, 0, 0} (R := ℤ) (S := K))) tensorEval
  rw [h, Adjunction.homEquiv_unit]
  simp only [CommAlgCat.extendScalars, toAlgebra_algebraMap, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    CommAlgCat.extendRestrictScalarsAdj, CommAlgCat.extendScalarsUnit]
  change tensorEval.hom ((1 : K) ⊗ₜ[ℤ] p) = evalTwo p
  rw [tensorEval, CommAlgCat.hom_ofHom, Algebra.TensorProduct.liftEquiv_tmul]
  exact one_smul K _

/-- The independent target differential basis has the pushed-out variable coordinates. -/
example (i : Fin 2) : basis i = cotangentTensor K B Q 1 (j (MvPolynomial.X i)) := basis_X i

/-- Scalar pushout preserves the ordered wedge's determinant value one. -/
example : detector (e.hom.hom (input 1 x)) = 1 := by simpa using image_value 1

/-- Exchanging the variables changes the actual pushed-out wedge coordinate to minus one. -/
example : detector (e.hom.hom (input 1 y)) = -1 := by
  rw [input, higherIso_tensor]
  simpa only [map_one, mul_one] using exchanged_value

/-- Coefficient two yields a genuinely nonzero pushed-out form in characteristic six. -/
example : detector (e.hom.hom (input 2 x)) = 2 ∧ e.hom.hom (input 2 x) ≠ 0 := by
  have hv : detector (e.hom.hom (input 2 x)) = 2 := by simpa using image_value 2
  refine ⟨hv, ?_⟩
  intro h
  rw [h, map_zero] at hv
  exact (by decide : (0 : K) ≠ 2) hv

/-- The weight-one pushout comparison has the same actual coefficient-two coordinate. -/
example : evaluateB (basis.repr
    ((cotangentIso ℤ K A P).hom.hom
      ((1 : B) ⊗ₜ[A] cotangentTensor ℤ A P 2 (MvPolynomial.X 0))) 0) = 2 := by
  rw [cotangentIso_tensor]
  have hc : cotangentTensor K B Q (2 : B) (j (MvPolynomial.X 0)) =
      (2 : B) • cotangentTensor K B Q 1 (j (MvPolynomial.X 0)) :=
    TensorProduct.tmul_eq_smul_one_tmul (R := Q.left) (2 : B)
      (KaehlerDifferential.D K Q.left (j (MvPolynomial.X 0)))
  change evaluateB (basis.repr
    (cotangentTensor K B Q ((1 : B) * algebraMap A B 2) (j (MvPolynomial.X 0))) 0) = 2
  rw [map_ofNat, one_mul, hc, ← basis_X 0, LinearEquiv.map_smul, Finsupp.smul_apply]
  simp

/-- The inverse comparison is evaluated on an independently specified target wedge. -/
example : e.inv.hom (output 1 x) = input 1 x := by
  exact higherIso_inv_tensor ℤ K A 1 P 1 x

/-- The actual square map gives a doubled differential wedge and the naturality square. -/
example : detector ((cotangentHigherMap K B 2 squareQ).hom (output 1 x)) = 2 ∧
    E.map (cotangentHigherMap ℤ A 2 squareOver) ≫ e.hom =
      e.hom ≫ cotangentHigherMap K B 2 squareQ :=
  ⟨square_value, higherIso_naturality ℤ K A 2 squareOver⟩

/-- The scalar adjunction evaluates the actual nonconstant algebra map at the first variable. -/
example : ((homEquiv ℤ K P.left Kobj) tensorEval).hom (MvPolynomial.X 0) = 2 := by
  rw [adjoint_value]
  simp [evalTwo]

/-- Precomposition in the algebra adjunction retains the actual square/evaluation order. -/
example : (homEquiv ℤ K P.left Kobj).symm
      (CommAlgCat.ofHom squareX ≫ (homEquiv ℤ K P.left Kobj) tensorEval) =
    (algebraFunctor ℤ K).map (CommAlgCat.ofHom squareX) ≫
      (homEquiv ℤ K P.left Kobj).symm ((homEquiv ℤ K P.left Kobj) tensorEval) ∧
    ((homEquiv ℤ K P.left Kobj) tensorEval).hom (squareX (MvPolynomial.X 0)) = 4 := by
  refine ⟨homEquiv_left_symm ℤ K _ _, ?_⟩
  rw [adjoint_value]
  simp [evalTwo, squareX]

/-- The actual detector can land in an independently lifted coefficient carrier. -/
example : liftedDetector (e.hom.hom (input 2 x)) = (ULift.up (2 : K) : ULift.{1} K) := by
  change ULift.up (detector (e.hom.hom (input 2 x))) = _
  rw [image_value]

end CotangentPushoutFormsTests

end
