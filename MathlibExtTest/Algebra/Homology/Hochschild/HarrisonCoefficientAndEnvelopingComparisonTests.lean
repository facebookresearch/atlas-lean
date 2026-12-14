/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricHarrisonDegreeOne
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricEnvelopingBarComparison
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Data.ZMod.Basic

/-!
# Coefficient naturality and enveloping endpoints over `ℤ/6`

The coefficient-two proper homology class of `X` is doubled through the actual
homology map. The public Kähler naturality square and the polynomial derivation
sending `X` to one detect `C(4)` along both routes.

The enveloping-bar comparison contracts endpoints `X` and `X+1` while retaining
the middle factor `X²`. Its coefficient naturality square doubles the returned
head and retains that same tensor tail.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HarrisonCoefficientAndEnvelopingComparison

private abbrev R := ZMod 6
private abbrev A := Polynomial R
private abbrev twiceCoefficient : A →ₗ[A] A := (2 : A) • LinearMap.id

private def harrisonX : (algebraPositiveQuotientComplex R A A).homology 1 :=
  (algebraPositiveHomologyOneClass R A A).hom
    ((algebraPositiveRelations R A A 1).mkQ
      ((Polynomial.C (2 : R)) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A))))

private def formRead : A ⊗[A] KaehlerDifferential R A →ₗ[A] A :=
  (Polynomial.mkDerivation R (1 : A)).liftKaehlerDifferential.comp
    (TensorProduct.lid A (KaehlerDifferential R A)).toLinearMap

private def liftedRead : ULift.{0} (A ⊗[A] KaehlerDifferential R A) →ₗ[A] A :=
  formRead.comp (ULift.moduleEquiv :
    ULift.{0} (A ⊗[A] KaehlerDifferential R A) ≃ₗ[A]
      A ⊗[A] KaehlerDifferential R A).toLinearMap

private lemma liftedRead_word (c : R) :
    liftedRead (ULift.up ((Polynomial.C c) ⊗ₜ[A]
      KaehlerDifferential.D R A (Polynomial.X : A))) = Polynomial.C c := by
  change (Polynomial.mkDerivation R (1 : A)).liftKaehlerDifferential
    ((TensorProduct.lid A (KaehlerDifferential R A)).toLinearMap
      ((Polynomial.C c) ⊗ₜ[A] KaehlerDifferential.D R A Polynomial.X)) = _
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, Polynomial.mkDerivation_X,
    smul_eq_mul, mul_one]

private lemma twiceCoefficient_C_two :
    twiceCoefficient (Polynomial.C (2 : R)) = Polynomial.C (4 : R) := by
  change (2 : A) * Polynomial.C (2 : R) = Polynomial.C (4 : R)
  have hc : (2 : A) = Polynomial.C (2 : R) := (Polynomial.C_ofNat 2).symm
  calc
    (2 : A) * Polynomial.C (2 : R) =
        Polynomial.C (2 : R) * Polynomial.C (2 : R) := by rw [hc]
    _ = Polynomial.C ((2 : R) * (2 : R)) := (map_mul Polynomial.C _ _).symm
    _ = Polynomial.C (4 : R) := congrArg Polynomial.C (by decide : (2 : R) * 2 = 4)

private def homologyRoute : A :=
  liftedRead ((algebraPositiveHomologyOneIsoKaehler R A A).hom.hom
    ((HomologicalComplex.homologyMap (algebraPositiveCoefficientMap R A twiceCoefficient)
      1).hom harrisonX))

private def differentialRoute : A :=
  liftedRead (algebraKaehlerCoefficientLift R A A twiceCoefficient
    ((algebraPositiveHomologyOneIsoKaehler R A A).hom.hom harrisonX))

private lemma differentialRoute_four : differentialRoute = Polynomial.C (4 : R) := by
  have hi : (algebraPositiveHomologyOneIsoKaehler R A A).hom.hom harrisonX =
      ULift.up ((Polynomial.C (2 : R)) ⊗ₜ[A]
        KaehlerDifferential.D R A (Polynomial.X : A)) :=
    algebraPositiveHomologyOneIsoKaehler_class_tprod R A A
      (Polynomial.C (2 : R)) (fun _ : Fin 1 => (Polynomial.X : A))
  have ht : algebraKaehlerCoefficientLift R A A twiceCoefficient
      (ULift.up ((Polynomial.C (2 : R)) ⊗ₜ[A]
        KaehlerDifferential.D R A (Polynomial.X : A))) =
      ULift.up ((Polynomial.C (4 : R)) ⊗ₜ[A]
        KaehlerDifferential.D R A (Polynomial.X : A)) := by
    change ULift.up ((TensorProduct.map twiceCoefficient
      (LinearMap.id : KaehlerDifferential R A →ₗ[A] KaehlerDifferential R A))
      ((Polynomial.C (2 : R)) ⊗ₜ[A] KaehlerDifferential.D R A Polynomial.X)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply, twiceCoefficient_C_two]
  change liftedRead (algebraKaehlerCoefficientLift R A A twiceCoefficient
    ((algebraPositiveHomologyOneIsoKaehler R A A).hom.hom harrisonX)) = _
  rw [hi, ht]
  exact liftedRead_word (4 : R)

/-- The actual proper-H₁ coefficient square detects four along both routes. -/
example : homologyRoute = Polynomial.C (4 : R) ∧
    differentialRoute = Polynomial.C (4 : R) := by
  have h := ConcreteCategory.congr_hom
    (algebraPositiveHomologyOneIsoKaehler_coefficient R A A twiceCoefficient) harrisonX
  change (algebraPositiveHomologyOneIsoKaehler R A A).hom.hom
      ((HomologicalComplex.homologyMap (algebraPositiveCoefficientMap R A twiceCoefficient)
        1).hom harrisonX) =
    algebraKaehlerCoefficientLift R A A twiceCoefficient
      ((algebraPositiveHomologyOneIsoKaehler R A A).hom.hom harrisonX) at h
  have hs : homologyRoute = differentialRoute := congrArg liftedRead h
  exact ⟨hs.trans differentialRoute_four, differentialRoute_four⟩

private def endpointWord : Fin 2 → A :=
  Fin.snoc (fun _ : Fin 1 => (Polynomial.X : A) ^ 2) (Polynomial.X + 1)

private def envelopingWord : (symmetricEnvelopingTensorComplex R A A).X 1 := by
  letI := Module.oppositeOfCommutingAction A A
  letI := Module.oppositeOfCommutingAction_smulComm A A (R := A)
  letI := Module.oppositeOfCommutingAction_smulComm A A (R := R)
  letI := Module.oppositeOfCommutingAction_isScalarTower A A (R := R)
  letI := EnvelopingCoefficient.rightEnvelopingModule R A A
  letI : Module R (AdjacentBar.envelopingBarDegree R A 1).carrier :=
    Module.compHom _ (algebraMap R (AdjacentBar.EnvelopingAlgebra R A))
  exact TensorProduct.Balanced.mk R (AdjacentBar.EnvelopingAlgebra R A) A
    (AdjacentBar.envelopingBarDegree R A 1).carrier (1 : A)
    ((Polynomial.X : A) ⊗ₜ[R] PiTensorProduct.tprod R endpointWord)

private def envelopingRead (x : (symmetricEnvelopingTensorComplex R A A).X 1) :
    A ⊗[R] TensorPower R 1 A :=
  (show A ⊗[R] TensorPower R 1 A from
    ((symmetricEnvelopingTensorChainIso R A A).hom.f 1).hom x)

private def doubledEnvelopingWord : (symmetricEnvelopingTensorComplex R A A).X 1 :=
  ((symmetricEnvelopingTensorComplexMap R A A twiceCoefficient).f 1).hom envelopingWord

private lemma envelopingRead_word :
    envelopingRead envelopingWord =
      ((Polynomial.X : A) * (Polynomial.X + 1)) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A) ^ 2) := by
  simpa only [envelopingRead, envelopingWord, endpointWord, Fin.snoc_last,
    Fin.init_snoc, smul_eq_mul, mul_one] using
    symmetricEnvelopingTensorChainIso_mk_tprod R A A 1 (1 : A) Polynomial.X endpointWord

private lemma envelopingRead_double :
    envelopingRead doubledEnvelopingWord =
      ((2 : A) * ((Polynomial.X : A) * (Polynomial.X + 1))) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A) ^ 2) := by
  have h := congrArg (fun f => f.f 1)
    (symmetricEnvelopingTensorChainIso_hom_naturality R A A twiceCoefficient)
  have hx := ConcreteCategory.congr_hom h envelopingWord
  change envelopingRead doubledEnvelopingWord =
    ((symmetricOriginalCoefficientChainMap R A A twiceCoefficient).f 1).hom
      (envelopingRead envelopingWord) at hx
  rw [envelopingRead_word, symmetricOriginalCoefficientChainMap_f] at hx
  change envelopingRead doubledEnvelopingWord =
    algebraCoefficientLevelMap R A twiceCoefficient 1
      (((Polynomial.X : A) * (Polynomial.X + 1)) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A) ^ 2)) at hx
  exact hx.trans ((algebraCoefficientLevelMap_tmul R A twiceCoefficient 1
    ((Polynomial.X : A) * (Polynomial.X + 1))
    (PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A) ^ 2))).trans (by rfl))

/-- Both endpoints enter the head; coefficient doubling retains the middle word. -/
example : envelopingRead envelopingWord =
      ((Polynomial.X : A) * (Polynomial.X + 1)) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A) ^ 2) ∧
    envelopingRead doubledEnvelopingWord =
      ((2 : A) * ((Polynomial.X : A) * (Polynomial.X + 1))) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun _ : Fin 1 => (Polynomial.X : A) ^ 2) :=
  ⟨envelopingRead_word, envelopingRead_double⟩

end MathlibExtTest.Algebra.Homology.HarrisonCoefficientAndEnvelopingComparison
