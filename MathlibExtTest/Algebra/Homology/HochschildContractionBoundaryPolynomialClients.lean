/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ContractionHomology
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ContractionLinearity
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ContractionDegreeOne
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic

/-!
# Nonzero polynomial contraction/b and coefficient controls

On the word 1⊗X⊗X²⊗X³ over Z[X], contraction gives
3X²⊗X⊗X². A tensor coefficient reader detects 3 in b e and
−3 in e b, so their vanishing sum tests the actual sign rather
than two separately zero operators. Normalization, a genuine
coefficient shear, and the torsion coefficient Z/3 are also used.

The Z/3 coefficient action is evaluation at X=0. Flatness is
explicitly disproved and is not required for the contraction laws.
No Connes B on this arbitrary coefficient module is constructed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HochschildContractionBoundaryPolynomial

open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Cartan

private abbrev A := Polynomial ℤ
private abbrev X : A := Polynomial.X

private def d : Derivation ℤ A A where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change Polynomial.derivative (p * q) = p * Polynomial.derivative q + q * Polynomial.derivative p
    rw [Polynomial.derivative_mul]
    ring

private def cubicWord : NonUnital.chainLevel ℤ A A 3 :=
  word ℤ A 3 1 ![X, X ^ 2, X ^ 3]

private abbrev cubicCoefficient : A := Polynomial.C 3 * X ^ 2

private theorem cubic_contraction :
    (contraction ℤ A d 2).hom cubicWord = wordTwo ℤ A cubicCoefficient X (X ^ 2) := by
  rw [cubicWord, UnitInsertion.contraction_word]
  simp [d, Polynomial.derivative_X_pow, word, wordTwo, hochschildDropLast]

/-- A native tensor reader for a specified head coefficient and tail coefficient. -/
private def coefficientReader (i j : ℕ) : NonUnital.chainLevel ℤ A A 1 →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    ((TensorProduct.map (Polynomial.lcoeff ℤ i) (Polynomial.lcoeff ℤ j)).comp
      (TensorProduct.map LinearMap.id
        (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => A) 0).toLinearMap))

private theorem coefficientReader_word (i j : ℕ) (a b : A) :
    coefficientReader i j (wordOne ℤ A a b) = a.coeff i * b.coeff j := by
  simp [coefficientReader, wordOne, word, TensorProduct.map_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod, TensorProduct.lid_tmul]

private theorem boundary_contraction_reader :
    coefficientReader 3 2
      ((NonUnital.bComplex ℤ A).d 2 1 ((contraction ℤ A d 2).hom cubicWord)) = 3 := by
  rw [cubic_contraction, boundary_two_word, map_add, map_sub,
    coefficientReader_word, coefficientReader_word, coefficientReader_word]
  have h₁ : cubicCoefficient * X = Polynomial.C 3 * X ^ 3 := by ring
  have h₂ : X * X ^ 2 = X ^ 3 := by ring
  have h₃ : X ^ 2 * cubicCoefficient = Polynomial.C 3 * X ^ 4 := by ring
  rw [h₁, h₂, h₃]
  norm_num [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private theorem contraction_boundary_reader :
    coefficientReader 3 2
      ((contraction ℤ A d 1).hom ((NonUnital.bComplex ℤ A).d 3 2 cubicWord)) = -3 := by
  have h := contraction_b_anticomm_apply ℤ A d 1 cubicWord
  have hread := congrArg (coefficientReader 3 2) h
  rw [map_add, map_zero, boundary_contraction_reader] at hread
  omega

-- The derivation and the cubic contraction are actual nonzero polynomial operations.
example : d X = 1 := by simp [d]

example : (contraction ℤ A d 2).hom cubicWord = wordTwo ℤ A cubicCoefficient X (X ^ 2) :=
  cubic_contraction

example : coefficientReader 3 2
    ((NonUnital.bComplex ℤ A).d 2 1 ((contraction ℤ A d 2).hom cubicWord)) = 3 :=
  boundary_contraction_reader

example : (NonUnital.bComplex ℤ A).d 2 1 ((contraction ℤ A d 2).hom cubicWord) ≠ 0 := by
  intro h
  have hr := congrArg (coefficientReader 3 2) h
  rw [boundary_contraction_reader, map_zero] at hr
  norm_num at hr

example : coefficientReader 3 2
    ((contraction ℤ A d 1).hom ((NonUnital.bComplex ℤ A).d 3 2 cubicWord)) = -3 :=
  contraction_boundary_reader

example : (contraction ℤ A d 1).hom ((NonUnital.bComplex ℤ A).d 3 2 cubicWord) ≠ 0 := by
  intro h
  have hr := congrArg (coefficientReader 3 2) h
  rw [contraction_boundary_reader, map_zero] at hr
  norm_num at hr

example : (contraction ℤ A d 1).hom ((NonUnital.bComplex ℤ A).d 3 2 cubicWord) +
    (NonUnital.bComplex ℤ A).d 2 1 ((contraction ℤ A d 2).hom cubicWord) = 0 :=
  contraction_b_anticomm_apply ℤ A d 1 cubicWord

-- The actual normalized maps retain the same signs and kill the full unit-tail relations.
example : (Symmetric.normalizedChainComplex ℤ A A).d 3 2 ≫ normalizedContraction ℤ A d 1 +
    normalizedContraction ℤ A d 2 ≫ (Symmetric.normalizedChainComplex ℤ A A).d 2 1 = 0 :=
  normalizedContraction_b_anticomm ℤ A d 1

example : (normalizedContraction ℤ A d 0).hom
    ((normalization ℤ A 1).hom (wordOne ℤ A 1 X)) =
      (normalization ℤ A 0).hom (wordZero ℤ A 1) := by
  have h := ConcreteCategory.congr_hom (normalization_contraction ℤ A d 0) (wordOne ℤ A 1 X)
  simpa [d] using h

example : (contraction ℤ A d 2).hom (word ℤ A 3 1 ![X, X ^ 2, 1]) = 0 := by
  rw [UnitInsertion.contraction_word]
  simp [d, word, hochschildDropLast]

example : (normalization ℤ A 2).hom
    ((contraction ℤ A d 2).hom (word ℤ A 3 1 ![X, 1, X ^ 3])) = 0 :=
  contraction_unit_normalization ℤ A d 2 1 ![X, 1, X ^ 3] 1 (by simp)

example : Coefficients.normalization ℤ A A 3 ≫
    Coefficients.normalizedContraction ℤ A A d 2 =
      Coefficients.contraction ℤ A A d 2 ≫ Coefficients.normalization ℤ A A 2 :=
  Coefficients.normalization_contraction ℤ A A d 2

-- A nonidentity coefficient shear is an actual map of symmetric A-modules.
private abbrev M := A × A

private def shear : M →ₗ[ℤ] M where
  toFun m := (m.1 + m.2, m.2)
  map_add' m n := by ext <;> simp <;> abel
  map_smul' r m := by ext <;> simp [smul_add]

private theorem shear_action (a : A) (m : M) : shear (a • m) = a • shear m := by
  ext <;> simp [shear, smul_add]

example : shear (0, 1) = (1, 1) := by simp [shear]

example : shear ≠ (LinearMap.id : M →ₗ[ℤ] M) := by
  intro h
  have hh := congrArg Prod.fst (DFunLike.congr_fun h (0, 1))
  simpa [shear] using hh

example : (Coefficients.contraction ℤ A M d 1).hom
    ((1, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ ![X, X ^ 2]) =
      -((2 * X, 2 * X) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X)) := by
  rw [Coefficients.contraction_tprod]
  simp [d, Polynomial.derivative_X_sq, Polynomial.C_eq_natCast, hochschildDropLast]

example : (ModuleCat.Algebra.Hochschild.linearMap (AlgHom.id ℤ A).toNonUnitalAlgHom shear 1).comp
    (Coefficients.contraction ℤ A M d 1).hom =
      (Coefficients.contraction ℤ A M d 1).hom.comp
        (ModuleCat.Algebra.Hochschild.linearMap (AlgHom.id ℤ A).toNonUnitalAlgHom shear 2) :=
  Coefficients.contraction_naturality (AlgHom.id ℤ A) shear shear_action d d (fun _ => rfl) 1

example : Coefficients.homologyContraction ℤ A M d 1 ≫
    HomologicalComplex.homologyMap
      (Symmetric.coefficientChainMap (AlgHom.id ℤ A) shear shear_action) 1 =
      HomologicalComplex.homologyMap
        (Symmetric.coefficientChainMap (AlgHom.id ℤ A) shear shear_action) 2 ≫
        Coefficients.homologyContraction ℤ A M d 1 :=
  Coefficients.homologyContraction_naturality (AlgHom.id ℤ A) shear shear_action d d (fun _ => rfl) 1

example : (Coefficients.algebraContraction ℤ A M d 2).restrictScalars ℤ =
    (Coefficients.contraction ℤ A M d 2).hom :=
  Coefficients.algebraContraction_restrictScalars ℤ A M d 2

example : Coefficients.normalizedContraction ℤ A M (d + d) 2 =
    Coefficients.normalizedContraction ℤ A M d 2 + Coefficients.normalizedContraction ℤ A M d 2 :=
  Coefficients.normalizedContraction_add ℤ A M d d 2

-- Evaluation at zero gives the genuinely torsion, nonflat coefficient Z/3.
private def augmentation : A →ₐ[ℤ] ZMod 3 := Polynomial.aeval 0

local instance : Algebra A (ZMod 3) := augmentation.toRingHom.toAlgebra
local instance : IsScalarTower ℤ A (ZMod 3) := IsScalarTower.of_algHom augmentation
local instance : SMulCommClass ℤ A (ZMod 3) where
  smul_comm r a m := by
    change (r : ZMod 3) * (augmentation a * m) = augmentation a * ((r : ZMod 3) * m)
    ring

private def torsionZeroReader : (Symmetric.chainComplex ℤ A (ZMod 3)).X 0 →ₗ[ℤ] ZMod 3 :=
  (Coefficients.zeroCoefficientEquiv ℤ A (ZMod 3)).toLinearMap

private theorem torsionZeroReader_word (m : ZMod 3) (a : Fin 0 → A) :
    torsionZeroReader (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ a) = m := by
  exact Coefficients.zeroCoefficientEquiv_tprod ℤ A (ZMod 3) m a

private theorem torsion_contraction_detected :
    torsionZeroReader ((Coefficients.contraction ℤ A (ZMod 3) d 0).hom
      ((1 : ZMod 3) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))) = 1 := by
  rw [Coefficients.contraction_zero_tprod, torsionZeroReader_word]
  simp [d]

private theorem torsion_not_flat : ¬ Module.Flat ℤ (ZMod 3) := by
  intro h
  letI := h
  have hr : IsSMulRegular ℤ (3 : ℤ) := by
    intro x y hxy
    change (3 : ℤ) * x = 3 * y at hxy
    omega
  have hz : IsSMulRegular (ZMod 3) (algebraMap ℤ (ZMod 3) 3) :=
    IsSMulRegular.of_flat (S := ZMod 3) hr
  have heq : algebraMap ℤ (ZMod 3) 3 • (1 : ZMod 3) =
      algebraMap ℤ (ZMod 3) 3 • (0 : ZMod 3) := by
    norm_num [Algebra.smul_def]
  exact one_ne_zero (hz heq)

example : ¬ Module.Flat ℤ (ZMod 3) := torsion_not_flat

example : (3 : ℤ) • (1 : ZMod 3) = 0 := by norm_num

example : torsionZeroReader ((Coefficients.contraction ℤ A (ZMod 3) d 0).hom
    ((1 : ZMod 3) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))) = 1 :=
  torsion_contraction_detected

example : (Coefficients.contraction ℤ A (ZMod 3) d 0).hom
    ((1 : ZMod 3) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X)) ≠ 0 := by
  intro h
  have hr := congrArg torsionZeroReader h
  rw [torsion_contraction_detected, map_zero] at hr
  exact one_ne_zero hr

example : (Coefficients.zeroCoefficientEquiv ℤ A (ZMod 3)).toLinearMap.comp
    (Coefficients.contraction ℤ A (ZMod 3) d 0).hom =
      Symmetric.degreeOneDerivation ℤ A (ZMod 3) d :=
  Coefficients.contraction_zero_reader ℤ A (ZMod 3) d

example : (Coefficients.normalizedZeroCoefficientEquiv ℤ A (ZMod 3)).toLinearMap.comp
    (Coefficients.normalizedContraction ℤ A (ZMod 3) d 0).hom =
      Symmetric.normalizedDegreeOneDerivation ℤ A (ZMod 3) d :=
  Coefficients.normalizedContraction_zero_reader ℤ A (ZMod 3) d

example : (Symmetric.chainComplex ℤ A (ZMod 3)).d 3 2 ≫
    Coefficients.contraction ℤ A (ZMod 3) d 1 +
      Coefficients.contraction ℤ A (ZMod 3) d 2 ≫ (Symmetric.chainComplex ℤ A (ZMod 3)).d 2 1 = 0 :=
  Coefficients.contraction_b ℤ A (ZMod 3) d 1

example : (Symmetric.normalizedChainComplex ℤ A (ZMod 3)).d 3 2 ≫
    Coefficients.normalizedContraction ℤ A (ZMod 3) d 1 +
      Coefficients.normalizedContraction ℤ A (ZMod 3) d 2 ≫
        (Symmetric.normalizedChainComplex ℤ A (ZMod 3)).d 2 1 = 0 :=
  Coefficients.normalizedContraction_b ℤ A (ZMod 3) d 1

example : Coefficients.homologyContraction ℤ A (ZMod 3) d 0 ≫
    HomologicalComplex.homologyMap (Symmetric.normalizationProjection ℤ A (ZMod 3)) 0 =
      HomologicalComplex.homologyMap (Symmetric.normalizationProjection ℤ A (ZMod 3)) 1 ≫
        Coefficients.normalizedHomologyContraction ℤ A (ZMod 3) d 0 :=
  Coefficients.normalization_homologyContraction ℤ A (ZMod 3) d 0

end MathlibExtTest.Algebra.Homology.HochschildContractionBoundaryPolynomial
