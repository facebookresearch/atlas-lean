/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Homology.Hochschild.BarDerivedChangeComparison
import MathlibExt.Algebra.Homology.Hochschild.DerivedCoefficientTransformation
import MathlibExt.Algebra.Homology.Hochschild.NormalizedDerivedCoefficientMaps
import MathlibExt.Algebra.Homology.Hochschild.CyclicDerivedGroundCoefficients
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Nonflat coefficients and a nonidentity polynomial change

The algebra is `ℤ[T]`, with its earned free ground-module structure. Its
coefficient bimodule is `(ℤ/2)[T]`, acted on by reduction modulo two; this
coefficient module is not flat over `ℤ`. Simultaneous substitutions `T ↦ T²`
preserve the two coefficient actions. They kill a nonzero degree-one derived
Hochschild class by an actual nonzero degree-two boundary.

The same substitutions exercise the actual lifted cyclic model, its arbitrary
ground-coefficient tensor functor, and its earned comparison to ordinary
coefficients. These are source and import clients of the written APIs.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

namespace ModuleCat.Algebra.Hochschild.DerivedNonflatTests

private abbrev C := ZMod 2
private abbrev A := Polynomial ℤ
private abbrev M := Polynomial C

private instance : Module.Projective ℤ A :=
  Module.Projective.of_basis (Polynomial.basisMonomials ℤ)

private def reduction : A →+* M := Polynomial.mapRingHom (Int.castRingHom C)
private instance : Algebra A M := reduction.toAlgebra

private instance : Module Aᵐᵒᵖ M := Module.oppositeOfCommutingAction A M
private instance : SMulCommClass A Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_actionsComm A M
private instance : SMulCommClass ℤ Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_smulComm A M (R := ℤ)
private instance : IsScalarTower ℤ Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_isScalarTower A M (R := ℤ)

private def reductionAlg : A →ₐ[ℤ] M where
  __ := reduction
  commutes' z := by simpa using reduction.map_intCast z

private def squareAlgebra : A →ₐ[ℤ] A := Polynomial.aeval ((Polynomial.X : A) ^ 2)
private def squareCoefficient : M →ₐ[C] M := Polynomial.aeval ((Polynomial.X : M) ^ 2)
private def squareCoefficientGround : M →ₐ[ℤ] M := squareCoefficient.restrictScalars ℤ
private def coefficientMap : M →ₗ[ℤ] M := squareCoefficientGround.toLinearMap

private theorem reduction_square :
    squareCoefficientGround.comp reductionAlg = reductionAlg.comp squareAlgebra := by
  apply Polynomial.algHom_ext
  simp [squareCoefficientGround, squareCoefficient, squareAlgebra, reductionAlg, reduction]

private theorem coefficientMap_left (a : A) (m : M) :
    coefficientMap (a • m) = squareAlgebra a • coefficientMap m := by
  change squareCoefficientGround (reduction a * m) =
    reduction (squareAlgebra a) * squareCoefficientGround m
  rw [squareCoefficientGround.map_mul]
  exact congrArg (fun x : M => x * squareCoefficientGround m)
    (DFunLike.congr_fun reduction_square a)

private theorem coefficientMap_right (a : A) (m : M) :
    coefficientMap (MulOpposite.op a • m) =
      MulOpposite.op (squareAlgebra a) • coefficientMap m := coefficientMap_left a m

private def semilinearCoefficientMap : M →ₛₗ[squareAlgebra.toRingHom] M where
  toFun := coefficientMap
  map_add' := coefficientMap.map_add
  map_smul' := coefficientMap_left

private theorem two_M : (2 : M) = 0 := by
  change Polynomial.C (2 : C) = 0
  norm_num

private theorem two_smul (m : M) : (2 : ℤ) • m = 0 := by
  norm_num [zsmul_eq_mul, two_M]

example : ¬ Module.Flat ℤ M := by
  intro hflat
  letI : Module.Flat ℤ M := hflat
  have hregular : IsRegular (2 : ℤ) := by
    constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun x : M => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular hregular
  exact one_ne_zero (hi (by rw [two_smul, smul_zero]))

example : squareAlgebra ≠ AlgHom.id ℤ A := by
  intro h
  have hx := DFunLike.congr_fun h (Polynomial.X : A)
  have h1 := congrArg (fun p : A => p.coeff 1) hx
  norm_num [squareAlgebra] at h1

example : coefficientMap (Polynomial.X : M) = Polynomial.X ^ 2 := by
  simp [coefficientMap, squareCoefficientGround, squareCoefficient]

private def δ : Derivation ℤ A A where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p * Polynomial.derivative q + q * Polynomial.derivative p
    rw [Polynomial.derivative_mul, mul_comm (Polynomial.derivative p) q, add_comm]

private def rawX : M ⊗[ℤ] TensorPower ℤ 1 A :=
  (1 : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X)
private def rawXSq : M ⊗[ℤ] TensorPower ℤ 1 A :=
  (1 : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X ^ 2)
private def rawXX : M ⊗[ℤ] TensorPower ℤ 2 A :=
  (1 : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 2 => Polynomial.X)

private theorem rawX_derivation : Symmetric.degreeOneDerivation ℤ A M δ rawX = 1 := by
  rw [rawX, Symmetric.degreeOneDerivation_tprod]
  change Polynomial.derivative (Polynomial.X : A) • (1 : M) = 1
  simp only [Polynomial.derivative_X, one_smul]

private def secondCoefficient : A →ₗ[ℤ] C :=
  ((Int.castRingHom C).toAddMonoidHom.toIntLinearMap).comp (Polynomial.lcoeff ℤ 2)

private def boundaryReader : M ⊗[ℤ] TensorPower ℤ 1 A →ₗ[ℤ] C :=
  (LinearMap.mul' ℤ C).comp
    ((TensorProduct.map ((Polynomial.lcoeff C 0).restrictScalars ℤ) secondCoefficient).comp
      (ModuleCat.Algebra.Hochschild.oneEquiv ℤ A M).toLinearMap)

private theorem boundaryReader_tprod (m : M) (a : Fin 1 → A) :
    boundaryReader (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) =
      m.coeff 0 * ((a 0).coeff 2 : C) := by
  rw [boundaryReader, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.Algebra.Hochschild.oneEquiv_tprod, TensorProduct.map_tmul]
  rfl

private theorem boundaryReader_rawXX :
    boundaryReader (Symmetric.algebraBoundary ℤ A M 1 rawXX) = -1 := by
  change boundaryReader
    (((ModuleCat.Algebra.Hochschild.chainComplex ℤ A M).d 2 1).hom rawXX) = -1
  rw [ModuleCat.Algebra.Hochschild.chainComplex_d]
  simp only [rawXX, ModuleCat.Algebra.Hochschild.boundary_two_tprod,
    map_add, map_sub, boundaryReader_tprod]
  change (reduction Polynomial.X).coeff 0 * ((Polynomial.X : A).coeff 2 : C) -
      (1 : M).coeff 0 * ((Polynomial.X * Polynomial.X : A).coeff 2 : C) +
      (reduction Polynomial.X).coeff 0 * ((Polynomial.X : A).coeff 2 : C) = -1
  norm_num [reduction, Polynomial.coeff_mul]

example : Symmetric.algebraBoundary ℤ A M 1 rawXX ≠ 0 := by
  intro h
  have hr := boundaryReader_rawXX
  rw [h, map_zero] at hr
  norm_num at hr

private theorem rawXX_boundary : Symmetric.algebraBoundary ℤ A M 1 rawXX = -rawXSq := by
  apply (ModuleCat.Algebra.Hochschild.oneEquiv ℤ A M).injective
  change ModuleCat.Algebra.Hochschild.oneEquiv ℤ A M
      ((ModuleCat.Algebra.Hochschild.boundary ℤ A M 1).hom rawXX) =
    ModuleCat.Algebra.Hochschild.oneEquiv ℤ A M (-rawXSq)
  rw [rawXX, ModuleCat.Algebra.Hochschild.oneEquiv_boundary_two_tprod,
    map_neg, rawXSq, ModuleCat.Algebra.Hochschild.oneEquiv_tprod]
  change (reduction Polynomial.X) ⊗ₜ[ℤ] (Polynomial.X : A) -
      (1 : M) ⊗ₜ[ℤ] (Polynomial.X * Polynomial.X : A) +
      (reduction Polynomial.X) ⊗ₜ[ℤ] (Polynomial.X : A) =
    -((1 : M) ⊗ₜ[ℤ] (Polynomial.X ^ 2 : A))
  have h2 : reduction Polynomial.X + reduction Polynomial.X = 0 := by
    rw [← two_mul, two_M, zero_mul]
  have ht : (reduction Polynomial.X) ⊗ₜ[ℤ] (Polynomial.X : A) +
      (reduction Polynomial.X) ⊗ₜ[ℤ] (Polynomial.X : A) = 0 := by
    rw [← TensorProduct.add_tmul, h2, TensorProduct.zero_tmul]
  rw [pow_two]
  abel

private abbrev K := Symmetric.chainComplex ℤ A M

private def rawClass (x : M ⊗[ℤ] TensorPower ℤ 1 A) : K.homology 1 :=
  ModuleCat.cycleClassAt K 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) x (by
      simp only [Symmetric.boundary_one_zero, ModuleCat.hom_zero, LinearMap.zero_apply])

private theorem rawClass_eq_zero_iff (x : M ⊗[ℤ] TensorPower ℤ 1 A) :
    rawClass x = 0 ↔ x ∈ LinearMap.range (Symmetric.algebraBoundary ℤ A M 1) := by
  rw [rawClass, ModuleCat.cycleClassAt_eq_zero_iff]
  change x ∈ LinearMap.range ((ModuleCat.Algebra.Hochschild.chainComplex ℤ A M).d 2 1).hom ↔ _
  simpa only [ModuleCat.Algebra.Hochschild.chainComplex_d]

private theorem rawClassX_ne_zero : rawClass rawX ≠ 0 := by
  intro h
  have hb := (rawClass_eq_zero_iff rawX).mp h
  exact Symmetric.degreeOneDerivation_not_boundary ℤ A M δ rawX
    (by rw [rawX_derivation]; exact one_ne_zero) hb

example : rawClass rawX ≠ 0 := rawClassX_ne_zero

private theorem rawClassXSq_zero : rawClass rawXSq = 0 := by
  apply (rawClass_eq_zero_iff rawXSq).mpr
  refine ⟨-rawXX, ?_⟩
  rw [map_neg, rawXX_boundary, neg_neg]

private def rawChange : K ⟶ K :=
  ModuleCat.Algebra.Hochschild.mapInSameUniverse squareAlgebra.toNonUnitalAlgHom coefficientMap
    coefficientMap_left coefficientMap_right

private theorem rawChange_X : (rawChange.f 1).hom rawX = rawXSq := by
  rw [rawChange, ModuleCat.Algebra.Hochschild.mapInSameUniverse_f,
    rawX, ModuleCat.Algebra.Hochschild.linearMap_tprod]
  simp [coefficientMap, squareCoefficientGround, squareCoefficient, squareAlgebra, rawXSq]

private theorem rawClass_naturality (a : K ⟶ K) (x : M ⊗[ℤ] TensorPower ℤ 1 A) :
    (HomologicalComplex.homologyMap a 1).hom (rawClass x) = rawClass ((a.f 1).hom x) :=
  ModuleCat.cycleClassAt_naturality K a 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) x
    (by simp only [Symmetric.boundary_one_zero, ModuleCat.hom_zero, LinearMap.zero_apply])
    (by simp only [Symmetric.boundary_one_zero, ModuleCat.hom_zero, LinearMap.zero_apply])

private theorem rawHomology_kills_X :
    ModuleCat.Algebra.Hochschild.rawHomologyLinearMap squareAlgebra.toNonUnitalAlgHom
      coefficientMap coefficientMap_left coefficientMap_right 1 (rawClass rawX) = 0 := by
  rw [ModuleCat.Algebra.Hochschild.rawHomologyLinearMap_eq_native]
  change (HomologicalComplex.homologyMap rawChange 1).hom (rawClass rawX) = 0
  rw [rawClass_naturality, rawChange_X, rawClassXSq_zero]

private def derivedX : AdjacentBar.derivedCoefficientObject ℤ A M 1 :=
  (AdjacentBar.coefficientHochschildHomologyIsoDerived ℤ A M 1).hom.hom (rawClass rawX)

private theorem derivedX_ne_zero : derivedX ≠ 0 :=
  AdjacentBar.derivedCoefficientClass_ne_zero ℤ A M 1 (rawClass rawX) rawClassX_ne_zero

example : derivedX ≠ 0 := derivedX_ne_zero

private def normalizedClassX : (Symmetric.normalizedChainComplex ℤ A M).homology 1 :=
  (HomologicalComplex.homologyMap (Symmetric.normalizationProjection ℤ A M) 1).hom (rawClass rawX)

example : normalizedClassX ≠ 0 := by
  let e := (Symmetric.normalizationHomotopyEquiv ℤ A M).toHomologyIso 1
  have he : e.hom = HomologicalComplex.homologyMap (Symmetric.normalizationProjection ℤ A M) 1 := by
    rw [show e.hom = HomologicalComplex.homologyMap
      (Symmetric.normalizationHomotopyEquiv ℤ A M).hom 1 from rfl,
      Symmetric.normalizationHomotopyEquiv_hom]
  intro h
  apply rawClassX_ne_zero
  apply e.toLinearEquiv.injective
  simpa only [he, normalizedClassX, map_zero] using h

example : (Symmetric.normalizedHochschildDerivedIso ℤ A M 1).hom.hom normalizedClassX =
    derivedX :=
  ConcreteCategory.congr_hom (Symmetric.normalizationProjection_derived ℤ A M 1) (rawClass rawX)

private theorem derivedChange_kills_X :
    AdjacentBar.derivedCoefficientBaseChange ℤ A M squareAlgebra coefficientMap
      coefficientMap_left coefficientMap_right 1 derivedX = 0 := by
  rw [derivedX, AdjacentBar.derivedCoefficientBaseChange_hochschild,
    rawHomology_kills_X, map_zero]

example : AdjacentBar.derivedCoefficientBaseChange ℤ A M squareAlgebra coefficientMap
    coefficientMap_left coefficientMap_right 1 derivedX = 0 := derivedChange_kills_X

example : ¬ Function.Injective (AdjacentBar.derivedCoefficientBaseChange ℤ A M
    squareAlgebra coefficientMap coefficientMap_left coefficientMap_right 1) := by
  intro hi
  exact derivedX_ne_zero (hi (derivedChange_kills_X.trans (map_zero _).symm))

private def coefficientTimesT : M →ₗ[ℤ] M :=
  ({ toFun := fun m => (Polynomial.X : M) * m
     map_zero' := mul_zero _
     map_add' := mul_add _ } : M →+ M).toIntLinearMap

private theorem coefficientTimesT_left (a : A) (m : M) :
    coefficientTimesT (a • m) = a • coefficientTimesT m := by
  change (Polynomial.X : M) * (reduction a * m) = reduction a * ((Polynomial.X : M) * m)
  rw [← mul_assoc, mul_comm (Polynomial.X : M) (reduction a), mul_assoc]

private theorem coefficientTimesT_right (a : Aᵐᵒᵖ) (m : M) :
    coefficientTimesT (a • m) = a • coefficientTimesT m := coefficientTimesT_left a.unop m

example :
    ((NatTrans.leftDerived (AdjacentBar.coefficientTensorTransformation ℤ A M coefficientTimesT
      coefficientTimesT_left coefficientTimesT_right) 1).app
        (AdjacentBar.regularEnvelopingTarget ℤ A)).hom =
      AdjacentBar.derivedCoefficientBaseChange ℤ A M (AlgHom.id ℤ A) coefficientTimesT
        coefficientTimesT_left (fun a m => coefficientTimesT_right (MulOpposite.op a) m) 1 :=
  AdjacentBar.derivedCoefficientBaseChange_eq_native_leftDerived ℤ A M coefficientTimesT
    coefficientTimesT_left coefficientTimesT_right 1

private def rawTX : M ⊗[ℤ] TensorPower ℤ 1 A :=
  (Polynomial.X : M) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Polynomial.X)

example : rawClass rawTX ≠ 0 := by
  intro h
  exact Symmetric.degreeOneDerivation_not_boundary ℤ A M δ rawTX (by
    rw [rawTX, Symmetric.degreeOneDerivation_tprod]
    change Polynomial.derivative (Polynomial.X : A) • (Polynomial.X : M) ≠ 0
    simpa only [Polynomial.derivative_X, one_smul] using
      (Polynomial.X_ne_zero : (Polynomial.X : M) ≠ 0))
    ((rawClass_eq_zero_iff rawTX).mp h)

example :
    (Symmetric.normalizedHochschildDerivedIso ℤ A (ULift.{0} M) 1).hom ≫
        Symmetric.symmetricDerivedCoefficientBaseChangeAt.{0, 0, 0, 0, 0, 0}
          ℤ squareAlgebra semilinearCoefficientMap 1 =
      HomologicalComplex.homologyMap
          (Symmetric.normalizedCoefficientMapAt.{0, 0, 0, 0, 0, 0} squareAlgebra
            (Symmetric.semilinearCoefficientGroundMap squareAlgebra semilinearCoefficientMap)
            (Symmetric.semilinearCoefficientGroundMap_smul squareAlgebra
              semilinearCoefficientMap)) 1 ≫
        (Symmetric.normalizedHochschildDerivedIso ℤ A (ULift.{0} M) 1).hom :=
  Symmetric.normalizedHochschildDerivedIso_baseChangeAt ℤ squareAlgebra semilinearCoefficientMap 1

private abbrev CM := ModuleCat.of ℤ M
private abbrev CK := CyclicCoefficients.cyclicModel.{0} ℤ A

example :
    CyclicCoefficients.baseChange ℤ squareAlgebra (ModuleCat.ofHom coefficientMap) 1 ≫
        (CyclicCoefficients.ordinaryCoefficientIso.{0, 0, 0, 0} ℤ A CM 1).hom =
      (CyclicCoefficients.ordinaryCoefficientIso.{0, 0, 0, 0} ℤ A CM 1).hom ≫
        HomologicalComplex.homologyMap
          (ResolvedCoefficientTensor.ordinaryBaseChange ℤ
            (CyclicCoefficients.algebraMap ℤ squareAlgebra) (ModuleCat.ofHom coefficientMap)) 1 :=
  CyclicCoefficients.ordinaryCoefficientIso_baseChange ℤ squareAlgebra
    (ModuleCat.ofHom coefficientMap) 1

private abbrev CB :=
  (((ModuleCat.uliftFunctor.{0, 0} ℤ).mapHomologicalComplex (.down ℕ)).mapHomologicalComplex
    (.down ℕ)).obj (NonUnital.cyclicBicomplex ℤ A)

private def cyclicZeroWord (a : A) : CK.X 0 :=
  (CB.ιTotal (.down ℕ) 0 0 0 rfl).hom
    (ULift.up (a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)))

private theorem cyclicAlgebraMap_zero_word (a : A) :
    ((CyclicCoefficients.algebraMap ℤ squareAlgebra).f 0).hom (cyclicZeroWord a) =
      cyclicZeroWord (squareAlgebra a) := by
  let b := NonUnital.cyclicBicomplexMap squareAlgebra.toNonUnitalAlgHom
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex₂.ιTotal_map b (.down ℕ) 0 0 0 rfl)
    (ULift.up (a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)))
  change ((CyclicCoefficients.algebraMap ℤ squareAlgebra).f 0).hom (cyclicZeroWord a) =
    (CB.ιTotal (.down ℕ) 0 0 0 rfl).hom
      (((b.f 0).f 0).hom
        (ULift.up (a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)))) at h
  rw [NonUnital.cyclicBicomplexMap_f_f, NonUnital.levelMapLift_apply,
    TensorPower.consLevelMap, TensorProduct.map_tmul, PiTensorProduct.map_tprod] at h
  have hempty : (fun i : Fin 0 => squareAlgebra (Fin.elim0 i)) =
      (fun i : Fin 0 => (Fin.elim0 i : A)) := by
    funext i
    exact Fin.elim0 i
  simpa only [hempty] using h

example : ((CyclicCoefficients.algebraMap ℤ squareAlgebra).f 0).hom
    (cyclicZeroWord (Polynomial.X : A)) = cyclicZeroWord (Polynomial.X ^ 2) := by
  rw [cyclicAlgebraMap_zero_word]
  simp [squareAlgebra]

private abbrev SF := ChainComplex.single₀ (ModuleCat.{0} ℤ)
private abbrev F0 := ModuleCat.tensorBifunctorAt.{0, 0, 0} ℤ

private instance (L P : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    HomologicalComplex.HasMapBifunctor L P F0 (.down ℕ) :=
  HomologicalComplex₂.hasTotalDownNat _

private def ordinaryZeroWord (a : A) (m : M) :
    (ResolvedCoefficientTensor.ordinaryModel ℤ CK CM).X 0 :=
  (HomologicalComplex.ιMapBifunctor CK (SF.obj CM) F0 (.down ℕ) 0 0 0 rfl).hom
    (cyclicZeroWord a ⊗ₜ[ℤ] m)

private theorem ordinaryChange_eq_tensorMap :
    ResolvedCoefficientTensor.ordinaryBaseChange ℤ
        (CyclicCoefficients.algebraMap ℤ squareAlgebra) (ModuleCat.ofHom coefficientMap) =
      HomologicalComplex.mapBifunctorMap (CyclicCoefficients.algebraMap ℤ squareAlgebra)
        (SF.map (ModuleCat.ofHom coefficientMap)) F0 (.down ℕ) := by
  let B := F0.mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)
  let a := CyclicCoefficients.algebraMap ℤ squareAlgebra
  let b := SF.map (ModuleCat.ofHom coefficientMap)
  change HomologicalComplex₂.total.map
      ((B.map (𝟙 CK)).app (SF.obj CM) ≫ (B.obj CK).map b) (.down ℕ) ≫
      HomologicalComplex₂.total.map
        ((B.map a).app (SF.obj CM) ≫ (B.obj CK).map (𝟙 (SF.obj CM))) (.down ℕ) =
    HomologicalComplex₂.total.map
      ((B.map a).app (SF.obj CM) ≫ (B.obj CK).map b) (.down ℕ)
  rw [B.map_id, NatTrans.id_app, Category.id_comp, (B.obj CK).map_id, Category.comp_id,
    ← HomologicalComplex₂.total.map_comp, (B.map a).naturality b]

private theorem ordinaryChange_zero_word (a : A) (m : M) :
    ((ResolvedCoefficientTensor.ordinaryBaseChange ℤ
      (CyclicCoefficients.algebraMap ℤ squareAlgebra) (ModuleCat.ofHom coefficientMap)).f 0).hom
        (ordinaryZeroWord a m) = ordinaryZeroWord (squareAlgebra a) (coefficientMap m) := by
  rw [ordinaryChange_eq_tensorMap]
  let b := SF.map (ModuleCat.ofHom coefficientMap)
  let aK := CyclicCoefficients.algebraMap ℤ squareAlgebra
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.ι_mapBifunctorMap aK b F0 (.down ℕ) 0 0 0 rfl)
    (cyclicZeroWord a ⊗ₜ[ℤ] m)
  change ((HomologicalComplex.mapBifunctorMap aK b F0 (.down ℕ)).f 0).hom
      (ordinaryZeroWord a m) =
    (HomologicalComplex.ιMapBifunctor CK (SF.obj CM) F0 (.down ℕ) 0 0 0 rfl).hom
      ((ModuleCat.tensorHomAt ℤ (𝟙 (CK.X 0)) (b.f 0)).hom
        ((ModuleCat.tensorHomAt ℤ (aK.f 0) (𝟙 ((SF.obj CM).X 0))).hom
          (cyclicZeroWord a ⊗ₜ[ℤ] m))) at h
  rw [ModuleCat.tensorHomAt_tmul, ModuleCat.tensorHomAt_tmul] at h
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ChainComplex.single₀_map_f_zero] at h
  rw [cyclicAlgebraMap_zero_word] at h
  simpa only [ordinaryZeroWord] using h

example :
    ((ResolvedCoefficientTensor.ordinaryBaseChange ℤ
      (CyclicCoefficients.algebraMap ℤ squareAlgebra) (ModuleCat.ofHom coefficientMap)).f 0).hom
        (ordinaryZeroWord (Polynomial.X : A) (Polynomial.X : M)) =
      ordinaryZeroWord (Polynomial.X ^ 2) (Polynomial.X ^ 2) := by
  rw [ordinaryChange_zero_word]
  simp [squareAlgebra, coefficientMap, squareCoefficientGround, squareCoefficient]

end ModuleCat.Algebra.Hochschild.DerivedNonflatTests
