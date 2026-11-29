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
  Algebra.TensorProduct.lift (R := ℤ) (S := K) (A := K) (B := ℤ) (C := K)
    (AlgHom.id K K) (Algebra.ofId ℤ K) (fun a b => Commute.all _ _)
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
  let b := polynomialCotangentBasis K B Q (Fin 2) presentation
  let e := ((cotangentFunctor K B).mapIso toQ).toLinearEquiv
  have hb : b i = cotangentTensor K B Qp 1 (MvPolynomial.X i) :=
    (Module.Basis.baseChange_apply (S := B)
      (KaehlerDifferential.mvPolynomialBasis K (Fin 2)) i).trans
        (congrArg (fun ω : KaehlerDifferential K (MvPolynomial (Fin 2) K) =>
          (1 : B) ⊗ₜ[MvPolynomial (Fin 2) K] ω)
            (KaehlerDifferential.mvPolynomialBasis_apply K (Fin 2) i))
  have hmap : basis i = e (b i) := Module.Basis.map_apply (b := b) (f := e) i
  have hCotangent := cotangentMap_tensor K B toQ.hom 1 (MvPolynomial.X i)
  have hVariable : toQ.hom.left.hom (MvPolynomial.X i) = j (MvPolynomial.X i) :=
    MvPolynomial.algebraTensorAlgEquiv_symm_X ℤ K i
  exact hmap.trans ((congrArg e hb).trans (hCotangent.trans
    (congrArg (cotangentTensor K B Q 1) hVariable)))

private instance higherGroundModule : Module K (cotangentHigherLevel K B 2 Q) :=
  Module.compHom _ (algebraMap K B)
private instance higherGroundTower : IsScalarTower K B (cotangentHigherLevel K B 2 Q) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

private def detector : cotangentHigherLevel K B 2 Q →ₗ[K] K :=
  evaluateB.toLinearMap.comp
    (((exteriorPower.alternatingMapLinearEquiv basis.det).comp
      (cotangentHigherExteriorIso K B 2 Q).hom.hom).restrictScalars K)
private def liftedDetector : cotangentHigherLevel K B 2 Q →ₗ[K] ULift.{1} K :=
  (ULift.moduleEquiv : ULift.{1} K ≃ₗ[K] K).symm.toLinearMap.comp detector
private abbrev output (b : B) (p : Fin 2 → S) :=
  cotangentHigherTensor K B 1 Q b (fun i => j (p i))
private abbrev input (a : ℤ) (p : Fin 2 → S) :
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
  rw [detector_tensor]
  have hb : (fun i : Fin 2 => cotangentTensor K B Q 1 (j (x i))) = basis := by
    funext i
    exact (basis_X i).symm
  rw [hb, Module.Basis.det_self, map_one, mul_one]
private lemma exchanged_value : detector (output 1 y) = -1 := by
  rw [detector_tensor, Module.Basis.det_apply, Matrix.det_fin_two]
  change evaluateB (1 : B) * evaluateB
    (basis.repr (cotangentTensor K B Q 1 (j (MvPolynomial.X 1))) 0 *
      basis.repr (cotangentTensor K B Q 1 (j (MvPolynomial.X 0))) 1 -
    basis.repr (cotangentTensor K B Q 1 (j (MvPolynomial.X 0))) 0 *
      basis.repr (cotangentTensor K B Q 1 (j (MvPolynomial.X 1))) 1) = -1
  rw [← basis_X 0, ← basis_X 1]
  simp
private lemma image_value (a : ℤ) : detector (e.hom.hom (input a x)) = (a : K) := by
  have hImage : e.hom.hom (input a x) = output (algebraUnit ℤ K A a) x := by
    have h := higherIso_tensor ℤ K A 1 P (1 : B) a x
    change e.hom.hom (input a x) = output ((1 : B) * algebraUnit ℤ K A a) x at h
    exact h.trans (congrArg (fun b : B => output b x) (one_mul _))
  have hEval : evaluateB (algebraUnit ℤ K A a) = (a : K) :=
    (Algebra.TensorProduct.lift_tmul (AlgHom.id K K) (Algebra.ofId ℤ K)
      (fun b c => Commute.all _ _) (1 : K) a).trans (one_mul _)
  exact (congrArg detector hImage).trans ((ordered_value _).trans hEval)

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
  rw [cotangentHigherMap_tensor, detector_tensor]
  have hv : (fun i : Fin 2 => cotangentTensor K B Q 1 (squareQ.left.hom (j (x i)))) =
      Function.update (fun i => basis i) 0 ((2 : B) • basis 0) := by
    funext i
    rw [square_j]
    fin_cases i
    · change cotangentTensor K B Q 1 (j (squareX (x (0 : Fin 2)))) = (2 : B) • basis 0
      have hs : squareX (x (0 : Fin 2)) = MvPolynomial.X (0 : Fin 2) ^ 2 := by
        simp only [squareX, x, MvPolynomial.aeval_X, if_pos rfl]
      have hp : j (squareX (x (0 : Fin 2))) = j (MvPolynomial.X (0 : Fin 2)) ^ 2 :=
        (congrArg j hs).trans ((algebraUnit ℤ K P.left).map_pow _ _)
      exact (congrArg (cotangentTensor K B Q 1) hp).trans
        (squared_differential.trans
          (congrArg (fun z => (2 : B) • z) (basis_X (0 : Fin 2)).symm))
    · change cotangentTensor K B Q 1 (j (squareX (x (1 : Fin 2)))) = basis 1
      have hs : squareX (x (1 : Fin 2)) = MvPolynomial.X (1 : Fin 2) := by
        simp only [squareX, x, MvPolynomial.aeval_X, if_neg (by decide : (1 : Fin 2) ≠ 0)]
      exact (congrArg (fun z => cotangentTensor K B Q 1 (j z)) hs).trans
        (basis_X (1 : Fin 2)).symm
  rw [hv, basis.det.map_update_smul, Function.update_eq_self, Module.Basis.det_self]
  simpa only [map_one, mul_one] using (map_natCast evaluateB 2)

private abbrev Kobj : CommAlgCat.{0} K := CommAlgCat.of K K
private def evalTwo : S →ₐ[ℤ] K :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 2 else 1)
private def tensorEval : (algebraFunctor ℤ K).obj P.left ⟶ Kobj :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift (R := ℤ) (S := K)
    (A := K) (B := S) (C := K) (AlgHom.id K K) evalTwo (fun a b => Commute.all _ _))
private abbrev algebraExtensionAt (a : Algebra ℤ K) : CommAlgCat.{0} ℤ ⥤ CommAlgCat.{0} K :=
  @CommAlgCat.extendScalarsOfAlgebra.{0, 0, 0} ℤ K _ _ a

private def extensionPoint (a : Algebra ℤ K) (p : S) : (algebraExtensionAt a).obj P.left :=
  letI : Algebra ℤ K := a
  letI : Module ℤ K := @Algebra.toModule ℤ K _ _ a
  (1 : K) ⊗ₜ[ℤ] p

private lemma extensionPoint_transport (a a' : Algebra ℤ K) (h : a = a') (p : S) :
    ((eqToIso (congrArg algebraExtensionAt h)).hom.app P.left).hom
      (extensionPoint a p) = extensionPoint a' p := by
  cases h
  rfl

private lemma adjoint_value (p : S) :
    ((homEquiv ℤ K P.left Kobj) tensorEval).hom p = evalTwo p := by
  let f := algebraMap ℤ K
  let e := eqToIso (CommAlgCat.extendScalars_algebraMap.{0, 0, 0} (R := ℤ) (S := K))
  have h := Adjunction.homEquiv_ofNatIsoLeft_apply
    (CommAlgCat.extendRestrictScalarsAdj.{0, 0, 0} f) e tensorEval
  rw [h, Adjunction.homEquiv_unit]
  change tensorEval.hom ((e.hom.app P.left).hom
    (((CommAlgCat.extendScalarsUnit f).app P.left).hom p)) = evalTwo p
  let a : Algebra ℤ K := f.toAlgebra
  have ha : a = (Ring.toIntAlgebra K) := by
    dsimp only [a, f]
  have hUnit : ((CommAlgCat.extendScalarsUnit f).app P.left).hom p =
      extensionPoint a p := CommAlgCat.extendScalarsUnit_app f P.left p
  have hTransport : (e.hom.app P.left).hom (extensionPoint a p) =
      extensionPoint (Ring.toIntAlgebra K) p :=
    extensionPoint_transport a (Ring.toIntAlgebra K) ha p
  have hEval : tensorEval.hom (extensionPoint (Ring.toIntAlgebra K) p) = evalTwo p := by
    letI : Algebra ℤ K := Ring.toIntAlgebra K
    letI : Module ℤ K := @Algebra.toModule ℤ K _ _ (Ring.toIntAlgebra K)
    change tensorEval.hom ((1 : K) ⊗ₜ[ℤ] p) = evalTwo p
    exact (Algebra.TensorProduct.lift_tmul (AlgHom.id K K) evalTwo
      (fun _ _ => Commute.all _ _) (1 : K) p).trans (one_mul _)
  exact (congrArg tensorEval.hom
    ((congrArg (e.hom.app P.left).hom hUnit).trans hTransport)).trans hEval

/-- The independent target differential basis has the pushed-out variable coordinates. -/
example (i : Fin 2) : basis i = cotangentTensor K B Q 1 (j (MvPolynomial.X i)) := basis_X i

/-- Scalar pushout preserves the ordered wedge's determinant value one. -/
example : detector (e.hom.hom (input 1 x)) = 1 := by simpa using image_value 1

/-- Exchanging the variables changes the actual pushed-out wedge coordinate to minus one. -/
example : detector (e.hom.hom (input 1 y)) = -1 := by
  rw [higherIso_tensor]
  change detector (output ((1 : B) * algebraUnit ℤ K A (1 : ℤ)) y) = -1
  rw [map_one, mul_one]
  exact exchanged_value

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
  have hImage := cotangentIso_tensor ℤ K A P (1 : B) (2 : A) (MvPolynomial.X 0)
  change (cotangentIso ℤ K A P).hom.hom
      ((1 : B) ⊗ₜ[A] cotangentTensor ℤ A P 2 (MvPolynomial.X 0)) =
    cotangentTensor K B Q ((1 : B) * algebraUnit ℤ K A (2 : A))
      (j (MvPolynomial.X 0)) at hImage
  have hCoefficient : (1 : B) * algebraUnit ℤ K A (2 : A) = (2 : B) :=
    (one_mul _).trans (map_natCast (algebraUnit ℤ K A) 2)
  have hTensor : cotangentTensor K B Q (2 : B) (j (MvPolynomial.X 0)) =
      (2 : B) • cotangentTensor K B Q 1 (j (MvPolynomial.X 0)) :=
    TensorProduct.tmul_eq_smul_one_tmul (R := Q.left) (2 : B)
      (KaehlerDifferential.D K Q.left (j (MvPolynomial.X 0)))
  have hValue : (cotangentIso ℤ K A P).hom.hom
      ((1 : B) ⊗ₜ[A] cotangentTensor ℤ A P 2 (MvPolynomial.X 0)) = (2 : B) • basis 0 :=
    hImage.trans ((congrArg (fun b : B => cotangentTensor K B Q b (j (MvPolynomial.X 0)))
      hCoefficient).trans (hTensor.trans (congrArg (fun z => (2 : B) • z) (basis_X 0).symm)))
  rw [hValue, LinearEquiv.map_smul, Finsupp.smul_apply]
  simp only [basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact map_natCast evaluateB 2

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
  exact (adjoint_value (MvPolynomial.X 0)).trans
    (MvPolynomial.aeval_X (fun i : Fin 2 => if i = 0 then (2 : K) else 1) (0 : Fin 2))

/-- Precomposition in the algebra adjunction retains the actual square/evaluation order. -/
example : (homEquiv ℤ K P.left Kobj).symm
      (CommAlgCat.ofHom squareX ≫ (homEquiv ℤ K P.left Kobj) tensorEval) =
    (algebraFunctor ℤ K).map (CommAlgCat.ofHom squareX) ≫
      (homEquiv ℤ K P.left Kobj).symm ((homEquiv ℤ K P.left Kobj) tensorEval) ∧
    ((homEquiv ℤ K P.left Kobj) tensorEval).hom (squareX (MvPolynomial.X 0)) = 4 := by
  refine ⟨homEquiv_left_symm ℤ K _ _, ?_⟩
  have hSquare : squareX (MvPolynomial.X (0 : Fin 2)) =
      (MvPolynomial.X (0 : Fin 2) : S) ^ 2 :=
    MvPolynomial.aeval_X _ (0 : Fin 2)
  have hEval : evalTwo (MvPolynomial.X (0 : Fin 2)) = (2 : K) :=
    MvPolynomial.aeval_X (fun i : Fin 2 => if i = 0 then (2 : K) else 1) (0 : Fin 2)
  exact (adjoint_value _).trans ((congrArg evalTwo hSquare).trans
    ((map_pow evalTwo (MvPolynomial.X (0 : Fin 2)) 2).trans
      ((congrArg (fun z : K => z ^ 2) hEval).trans (by decide : (2 : K) ^ 2 = 4))))

/-- The actual detector can land in an independently lifted coefficient carrier. -/
example : liftedDetector (e.hom.hom (input 2 x)) = (ULift.up (2 : K) : ULift.{1} K) := by
  change ULift.up (detector (e.hom.hom (input 2 x))) = _
  rw [image_value]
  norm_num

end CotangentPushoutFormsTests

end
