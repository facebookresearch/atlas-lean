/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.ExteriorCoefficientMaps
public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.FilteredCoefficientMaps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Noninjective coefficient transport of an original polynomial Koszul boundary

The original two-variable degree-two exterior word is defined before any coordinate reader.
Its actual differential has coefficients `+X₀` and `-X₁`. Integer-to-mod-four coefficient
change preserves the literal differential and the native filtration quotient class.

An independent degree-one monomial reader annihilates the lower filtration and detects the
original quotient classes. Coefficient two is nonzero on the mapped class and kills it after
two applications; coefficient three squares to the identity. The source multiple by four is
nonzero before coefficient change and is killed afterwards.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory KoszulComplex

namespace MathlibExtTest.KoszulComplex.PolynomialCoefficientModFour

attribute [local implicit_reducible] KoszulComplex.complex

private def topIndex : Set.powersetCard (Fin 2) 2 :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin 2))

private def leftIndex : Set.powersetCard (Fin 2) 1 :=
  Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb (1 : Fin 2))

private def rightIndex : Set.powersetCard (Fin 2) 1 :=
  Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb (0 : Fin 2))

private theorem topEnumeration :
    Set.powersetCard.ofFinEmbEquiv.symm topIndex = OrderEmbedding.refl (Fin 2) :=
  Equiv.symm_apply_apply _ _

private theorem erase_zero : polynomialEraseIndex 1 topIndex (0 : Fin 2) = rightIndex := by
  unfold polynomialEraseIndex
  rw [topEnumeration]
  rfl

private theorem erase_one : polynomialEraseIndex 1 topIndex (1 : Fin 2) = leftIndex := by
  unfold polynomialEraseIndex
  rw [topEnumeration]
  rfl

private theorem left_ne_right : leftIndex ≠ rightIndex := by
  intro h
  have he := Set.powersetCard.ofFinEmbEquiv.injective h
  have hv := congrArg (fun e : Fin 1 ↪o Fin 2 => e 0) he
  change (0 : Fin 2) = (1 : Fin 2) at hv
  exact (by decide : (0 : Fin 2) ≠ 1) hv

variable (A : Type) [CommRing A]

local notation "P" A => MvPolynomial (Fin 2) A
local notation "C" A => Set.powersetCard (Fin 2) 1 →₀ P A
local notation "F" A => polynomialCoefficientFiltration (I := Fin 2) A 1 1
local notation "Q" A => C A ⧸ F A

private def word : (polynomialComplex (I := Fin 2) A).X 2 :=
  polynomialExteriorBasis A 2 topIndex

private def originalBoundary : (polynomialComplex (I := Fin 2) A).X 1 :=
  ((polynomialComplex (I := Fin 2) A).d 2 1).hom (word A)

private def boundaryCoordinates : C A :=
  (polynomialExteriorBasis A 1).repr (originalBoundary A)

private def originalClass : Q A := (F A).mkQ (boundaryCoordinates A)

private def minusReader : C A →ₗ[A] A where
  toFun c := (c leftIndex).coeff (Finsupp.single (1 : Fin 2) 1)
  map_add' c d := by simp only [Finsupp.add_apply, MvPolynomial.coeff_add]
  map_smul' a c := by simp only [Finsupp.smul_apply, MvPolynomial.coeff_smul]

private def plusReader : C A →ₗ[A] A where
  toFun c := (c rightIndex).coeff (Finsupp.single (0 : Fin 2) 1)
  map_add' c d := by simp only [Finsupp.add_apply, MvPolynomial.coeff_add]
  map_smul' a c := by simp only [Finsupp.smul_apply, MvPolynomial.coeff_smul]

private theorem minusReader_annihilates_filtration : F A ≤ LinearMap.ker (minusReader A) := by
  intro c hc
  change (c leftIndex).coeff (Finsupp.single (1 : Fin 2) 1) = 0
  have hp := ((polynomialCoefficientFiltration_mem_iff A 1 1 (by omega) c).mp hc) leftIndex
  rw [MvPolynomial.restrictTotalDegree, MvPolynomial.mem_restrictSupport_iff] at hp
  by_contra hne
  have he := hp (MvPolynomial.mem_support_iff.mpr hne)
  have hdegree : (Finsupp.single (1 : Fin 2) 1).degree = 1 := by simp
  rw [hdegree] at he
  omega

private def quotientMinusReader : Q A →ₗ[A] A :=
  (F A).liftQ (minusReader A) (minusReader_annihilates_filtration A)

private theorem boundaryCoordinates_eq : boundaryCoordinates A =
    Finsupp.single rightIndex (MvPolynomial.X (0 : Fin 2)) -
      Finsupp.single leftIndex (MvPolynomial.X (1 : Fin 2)) := by
  classical
  have hr := polynomialCoefficientDifferential_repr (I := Fin 2) A 1 (word A)
  rw [word, Module.Basis.repr_self] at hr
  have hd := polynomialCoefficientDifferential_single (I := Fin 2) A 1 topIndex (1 : P A)
  have hd' : polynomialCoefficientDifferential A 1 (Finsupp.single topIndex (1 : P A)) =
      Finsupp.single rightIndex (MvPolynomial.X (0 : Fin 2)) -
        Finsupp.single leftIndex (MvPolynomial.X (1 : Fin 2)) := by
    simpa only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, topEnumeration,
      erase_zero, erase_one, pow_zero, pow_one, one_smul, neg_one_smul,
      one_mul, sub_eq_add_neg] using hd
  unfold boundaryCoordinates originalBoundary
  change (polynomialExteriorBasis A 1).repr
    (((complex (P A) (Fin 2 →₀ P A) (finsuppFunctional (P A) MvPolynomial.X)).d 2 1).hom
      (word A)) = _
  rw [complex_d_succ, ModuleCat.hom_ofHom]
  exact hr.symm.trans hd'

private theorem boundary_minus : boundaryCoordinates A leftIndex =
    -MvPolynomial.X (1 : Fin 2) := by
  classical
  rw [boundaryCoordinates_eq]
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne left_ne_right, zero_sub]

private theorem boundary_plus : boundaryCoordinates A rightIndex =
    MvPolynomial.X (0 : Fin 2) := by
  classical
  rw [boundaryCoordinates_eq]
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne left_ne_right.symm, sub_zero]

private theorem original_minus_read : minusReader A (boundaryCoordinates A) = (-1 : A) := by
  change (boundaryCoordinates A leftIndex).coeff (Finsupp.single (1 : Fin 2) 1) = _
  rw [boundary_minus, MvPolynomial.coeff_neg, MvPolynomial.coeff_X_same]

private theorem original_plus_read : plusReader A (boundaryCoordinates A) = (1 : A) := by
  change (boundaryCoordinates A rightIndex).coeff (Finsupp.single (0 : Fin 2) 1) = _
  rw [boundary_plus, MvPolynomial.coeff_X_same]

private theorem originalClass_read : quotientMinusReader A (originalClass A) = (-1 : A) := by
  change minusReader A (boundaryCoordinates A) = _
  exact original_minus_read A

private def intFour : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)

private theorem boundaryCoefficientMap :
    polynomialCoefficientBaseMap intFour 1 (boundaryCoordinates ℤ) =
      boundaryCoordinates (ZMod 4) := by
  rw [boundaryCoordinates_eq, boundaryCoordinates_eq, map_sub,
    polynomialCoefficientBaseMap_single, polynomialCoefficientBaseMap_single,
    MvPolynomial.map_X, MvPolynomial.map_X]

private def sourceTopClass :
    ((Set.powersetCard (Fin 2) 2 →₀ P ℤ) ⧸
      polynomialCoefficientFiltration (I := Fin 2) ℤ 2 1) :=
  (polynomialCoefficientFiltration (I := Fin 2) ℤ 2 1).mkQ
    ((polynomialExteriorBasis ℤ 2).repr (word ℤ))

private theorem source_quotient_differential :
    polynomialCoefficientQuotientDifferential (R := ℤ) 1 1 sourceTopClass =
      originalClass ℤ := by
  rw [sourceTopClass, polynomialCoefficientQuotientDifferential_mk]
  rw [polynomialCoefficientDifferential_repr]
  rfl

private def scalarTwo : Module.End (ZMod 4) (Q (ZMod 4)) := 2 • LinearMap.id

private def scalarThree : Module.End (ZMod 4) (Q (ZMod 4)) := 3 • LinearMap.id

/-- The original integer class is detected before coefficient change. -/
theorem integer_class_read : quotientMinusReader ℤ (originalClass ℤ) = -1 :=
  originalClass_read ℤ

/-- The original integer quotient class is nonzero. -/
theorem integer_class_nonzero : originalClass ℤ ≠ 0 := by
  intro h
  have hr := integer_class_read
  rw [h, map_zero] at hr
  norm_num at hr

/-- Native coefficient change carries the original quotient class, without an Iso premise. -/
theorem mapped_original_class :
    polynomialCoefficientQuotientMap intFour 1 1 (originalClass ℤ) =
      originalClass (ZMod 4) := by
  rw [originalClass, polynomialCoefficientQuotientMap_mk, boundaryCoefficientMap]
  rfl

/-- The original target signed reader is three in characteristic four. -/
theorem modFour_class_read : quotientMinusReader (ZMod 4) (originalClass (ZMod 4)) = 3 := by
  simpa using originalClass_read (ZMod 4)

/-- The actual mapped quotient class remains nonzero. -/
theorem modFour_class_nonzero : originalClass (ZMod 4) ≠ 0 := by
  intro h
  have hr := modFour_class_read
  rw [h, map_zero] at hr
  exact (by decide : (0 : ZMod 4) ≠ 3) hr

/-- The actual target differential of the mapped original exterior word is the mapped boundary. -/
theorem original_differential_transport :
    polynomialExteriorBaseMap intFour 1 (originalBoundary ℤ) =
      originalBoundary (ZMod 4) := by
  unfold originalBoundary
  change polynomialExteriorBaseMap intFour 1
      (differential (P ℤ) (Fin 2 →₀ P ℤ) (finsuppFunctional (P ℤ) MvPolynomial.X) 1 (word ℤ)) =
    differential (P (ZMod 4)) (Fin 2 →₀ P (ZMod 4))
      (finsuppFunctional (P (ZMod 4)) MvPolynomial.X) 1 (word (ZMod 4))
  rw [polynomialExteriorBaseMap_differential, word, polynomialExteriorBaseMap_basis]

/-- Actual quotient differential naturality applies to the same original top class. -/
theorem quotient_differential_transport :
    polynomialCoefficientQuotientDifferential (R := ZMod 4) 1 1
        (polynomialCoefficientQuotientMap intFour 2 1 sourceTopClass) =
      originalClass (ZMod 4) := by
  have h := LinearMap.congr_fun
    (polynomialCoefficientQuotientMap_differential intFour 1 1) sourceTopClass
  change polynomialCoefficientQuotientMap intFour 1 1
      (polynomialCoefficientQuotientDifferential (R := ℤ) 1 1 sourceTopClass) = _ at h
  rw [source_quotient_differential, mapped_original_class] at h
  exact h.symm

/-- The native scalar-two endomorphism is nonzero on the original target class. -/
theorem scalarTwo_class_read :
    quotientMinusReader (ZMod 4) (scalarTwo (originalClass (ZMod 4))) = 2 := by
  change quotientMinusReader (ZMod 4) ((2 : ZMod 4) • originalClass (ZMod 4)) = _
  rw [map_smul, modFour_class_read]

/-- One application of scalar two does not annihilate the original class. -/
theorem scalarTwo_class_nonzero : scalarTwo (originalClass (ZMod 4)) ≠ 0 := by
  intro h
  have hr := scalarTwo_class_read
  rw [h, map_zero] at hr
  exact (by decide : (0 : ZMod 4) ≠ 2) hr

/-- Two applications of the actual native scalar-two endomorphism annihilate the class. -/
theorem scalarTwo_twice_class : scalarTwo (scalarTwo (originalClass (ZMod 4))) = 0 := by
  change (2 : ZMod 4) • ((2 : ZMod 4) • originalClass (ZMod 4)) = 0
  rw [smul_smul]
  have h : (2 : ZMod 4) * 2 = 0 := by decide
  rw [h, zero_smul]

/-- Scalar two is not injective on the actual native quotient module. -/
theorem scalarTwo_not_injective : ¬ Function.Injective scalarTwo := by
  intro h
  have hz : scalarTwo (originalClass (ZMod 4)) = 0 := by
    apply h
    rw [scalarTwo_twice_class, map_zero]
  exact scalarTwo_class_nonzero hz

/-- Scalar three has a different original quotient readout. -/
theorem scalarThree_class_read :
    quotientMinusReader (ZMod 4) (scalarThree (originalClass (ZMod 4))) = 1 := by
  change quotientMinusReader (ZMod 4) ((3 : ZMod 4) • originalClass (ZMod 4)) = _
  rw [map_smul, modFour_class_read]

/-- The actual scalar-three native module endomorphism squares to the identity. -/
theorem scalarThree_square :
    scalarThree * scalarThree = (1 : Module.End (ZMod 4) (Q (ZMod 4))) := by
  ext q
  change (3 : ZMod 4) • ((3 : ZMod 4) • q) = q
  rw [smul_smul]
  have h : (3 : ZMod 4) * 3 = 1 := by decide
  rw [h, one_smul]

/-- Four times the original integer boundary is independently detected as nonzero. -/
theorem four_integer_boundary_nonzero : (4 : ℤ) • boundaryCoordinates ℤ ≠ 0 := by
  intro h
  have hr := congrArg (plusReader ℤ) h
  rw [map_smul, original_plus_read, map_zero] at hr
  norm_num at hr

/-- The same original nonzero boundary multiple is killed by coefficient reduction. -/
theorem four_integer_boundary_maps_zero :
    polynomialCoefficientBaseMap intFour 1 ((4 : ℤ) • boundaryCoordinates ℤ) = 0 := by
  rw [polynomialCoefficientBaseMap_smul]
  have h : intFour 4 = 0 := by decide
  rw [h, zero_smul]

/-- The actual coefficient map is noninjective on the original coordinate module. -/
theorem coefficient_map_not_injective :
    ¬ Function.Injective (polynomialCoefficientBaseMap (I := Fin 2) intFour 1) := by
  intro h
  have hz : (4 : ℤ) • boundaryCoordinates ℤ = 0 := by
    apply h
    rw [four_integer_boundary_maps_zero, map_zero]
  exact four_integer_boundary_nonzero hz

/-- Native underlying module-end scalar transport is available at the original nonzero boundary. -/
theorem native_moduleEnd_transport :
    (polynomialCoefficientBaseMap (I := Fin 2) intFour 1).toIntLinearMap.comp
        ((2 • (LinearMap.id : Module.End ℤ (C ℤ))).restrictScalars ℤ) =
      ((2 • (LinearMap.id : Module.End (ZMod 4) (C (ZMod 4)))).restrictScalars ℤ).comp
        (polynomialCoefficientBaseMap intFour 1).toIntLinearMap :=
  polynomialCoefficientBaseMap_moduleEnd_smul intFour 1 2

end MathlibExtTest.KoszulComplex.PolynomialCoefficientModFour
