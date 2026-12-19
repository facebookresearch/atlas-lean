/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.CoefficientCutoffMaps
public import Mathlib.Tactic

/-!
# A nontrivial coefficient action on the original polynomial Koszul complex

The coefficient ring is `ℤ[Y]`. Its actual endomorphism `p ↦ C(p(0))` fixes one and kills the
original nonzero coefficient `Y`. The outer Koszul variables are a separate two-element family.
The original exterior word `C(Y)e₀∧e₁` is defined before its coordinate reader.

The whole underlying chain endomorphism is idempotent and kills that nonzero word. Its native
integer-linear degree endomorphism is idempotent and is not the identity. No endomorphism linear
over `ℤ[Y]` has those actual values: coefficient linearity would preserve `Y` times the fixed
exterior basis vector. This makes the scalar distinction visible in a concrete original model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory KoszulComplex

namespace MathlibExtTest.KoszulComplex.PolynomialCoefficientEnd

attribute [local implicit_reducible] KoszulComplex.complex

private abbrev B := MvPolynomial (Fin 1) ℤ
private abbrev P := MvPolynomial (Fin 2) B
private abbrev V := Fin 2 →₀ P
private abbrev K := polynomialComplex (I := Fin 2) B

private def innerVariable : B := MvPolynomial.X (0 : Fin 1)

private def collapse : B →+* B :=
  (MvPolynomial.C : ℤ →+* B).comp (MvPolynomial.constantCoeff : B →+* ℤ)

private def topIndex : Set.powersetCard (Fin 2) 2 :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin 2))

private def basisWord : K.X 2 := polynomialExteriorBasis B 2 topIndex

private def originalWord : K.X 2 := (MvPolynomial.C innerVariable : P) • basisWord

private def originalZeroWord : K.X 0 :=
  (exteriorPower.zeroEquiv P V).symm (MvPolynomial.C innerVariable)

private def nativeEnd : Module.End ℤ (K.X 2) :=
  ((polynomialUnderlyingEnd (I := Fin 2) B collapse).f 2).hom.toIntLinearMap

private def lowerClass :
    (Set.powersetCard (Fin 2) 2 →₀ P) ⧸
      polynomialCoefficientFiltration (I := Fin 2) B 2 1 :=
  (polynomialCoefficientFiltration (I := Fin 2) B 2 1).mkQ
    ((polynomialExteriorBasis B 2).repr originalWord)

private def upperClass :
    (Set.powersetCard (Fin 2) 2 →₀ P) ⧸
      polynomialCoefficientFiltration (I := Fin 2) B 2 2 :=
  (polynomialCoefficientFiltration (I := Fin 2) B 2 2).mkQ
    ((polynomialExteriorBasis B 2).repr originalWord)

private theorem collapse_innerVariable : collapse innerVariable = 0 := by
  change MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.X (0 : Fin 1) : B)) = 0
  rw [MvPolynomial.constantCoeff_X, map_zero]

private theorem collapse_comp_self : collapse.comp collapse = collapse := by
  apply RingHom.ext
  intro p
  change MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.C
      (MvPolynomial.constantCoeff p) : B)) = MvPolynomial.C (MvPolynomial.constantCoeff p)
  rw [MvPolynomial.constantCoeff_C]

private theorem originalWord_repr :
    (polynomialExteriorBasis B 2).repr originalWord =
      Finsupp.single topIndex (MvPolynomial.C innerVariable) := by
  classical
  rw [originalWord, basisWord, map_smul, Module.Basis.repr_self, Finsupp.smul_single]
  simp only [smul_eq_mul, mul_one]

private theorem originalWord_read :
    MvPolynomial.coeff (Finsupp.single (0 : Fin 1) 1)
      (MvPolynomial.constantCoeff ((polynomialExteriorBasis B 2).repr originalWord topIndex)) =
        (1 : ℤ) := by
  rw [originalWord_repr, Finsupp.single_eq_same, MvPolynomial.constantCoeff_C]
  exact MvPolynomial.coeff_X_same (0 : Fin 1)

private theorem originalWord_nonzero : originalWord ≠ 0 := by
  intro h
  have hr := originalWord_read
  rw [h, map_zero, Finsupp.zero_apply, map_zero, MvPolynomial.coeff_zero] at hr
  norm_num at hr

private theorem originalWord_is_coefficient_smul : originalWord = innerVariable • basisWord := by
  change (algebraMap B P innerVariable) • basisWord = innerVariable • basisWord
  exact IsScalarTower.algebraMap_smul P innerVariable basisWord

private theorem nativeEnd_basis : nativeEnd basisWord = basisWord := by
  change polynomialExteriorBaseMap collapse 2 (polynomialExteriorBasis B 2 topIndex) = _
  exact polynomialExteriorBaseMap_basis collapse 2 topIndex

private theorem nativeEnd_originalWord : nativeEnd originalWord = 0 := by
  change polynomialExteriorBaseMap collapse 2
    ((MvPolynomial.C innerVariable : P) • polynomialExteriorBasis B 2 topIndex) = 0
  rw [polynomialExteriorBaseMap_smul_basis, MvPolynomial.map_C, collapse_innerVariable,
    map_zero, zero_smul]

private theorem originalZeroWord_aug :
    ((polynomialUnderlyingAugmentation (I := Fin 2) B).f 0).hom originalZeroWord =
      ULift.up innerVariable := by
  change ((polynomialAugmentation (I := Fin 2) B).f 0).hom
    ((exteriorPower.zeroEquiv P V).symm (MvPolynomial.C innerVariable)) = _
  rw [polynomialAugmentation_apply, LinearEquiv.apply_symm_apply, MvPolynomial.constantCoeff_C]

/-- The original coefficient is nonzero before the actual coefficient endomorphism acts. -/
theorem innerVariable_nonzero : innerVariable ≠ 0 := by
  intro h
  have hr := MvPolynomial.coeff_X_same (R := ℤ) (0 : Fin 1)
  change innerVariable.coeff (Finsupp.single (0 : Fin 1) 1) = 1 at hr
  rw [h, MvPolynomial.coeff_zero] at hr
  norm_num at hr

/-- The same nonzero original coefficient is killed by the actual endomorphism. -/
theorem actual_coefficient_annihilation : collapse innerVariable = 0 := collapse_innerVariable

/-- The original exterior word has an independently computed nonzero coordinate. -/
theorem raw_original_word_nonzero : originalWord ≠ 0 := originalWord_nonzero

/-- The actual whole-chain map kills the same original nonzero word. -/
theorem whole_chain_original_word_zero :
    ((polynomialUnderlyingEnd (I := Fin 2) B collapse).f 2).hom originalWord = 0 :=
  nativeEnd_originalWord

/-- The actual whole-chain map fixes the original exterior basis vector. -/
theorem whole_chain_basis_fixed :
    ((polynomialUnderlyingEnd (I := Fin 2) B collapse).f 2).hom basisWord = basisWord :=
  nativeEnd_basis

/-- The actual whole underlying chain endomorphism is idempotent. -/
theorem whole_chain_idempotent :
    End.of (polynomialUnderlyingEnd (I := Fin 2) B collapse) *
        End.of (polynomialUnderlyingEnd B collapse) =
      End.of (polynomialUnderlyingEnd B collapse) := by
  rw [← polynomialUnderlyingEnd_mul, collapse_comp_self]

/-- Native underlying integer-linear module-end multiplication reads the whole-chain action. -/
theorem native_moduleEnd_idempotent : nativeEnd * nativeEnd = nativeEnd := by
  have h := polynomialUnderlyingEnd_f_moduleEnd_mul (I := Fin 2) B collapse collapse 2
  rw [collapse_comp_self] at h
  change nativeEnd = nativeEnd * nativeEnd at h
  exact h.symm

/-- The actual native underlying module endomorphism differs from the identity. -/
theorem native_moduleEnd_ne_identity : nativeEnd ≠ 1 := by
  intro h
  have hr := LinearMap.congr_fun h originalWord
  change nativeEnd originalWord = originalWord at hr
  rw [nativeEnd_originalWord] at hr
  exact originalWord_nonzero hr.symm

/-- Coefficient-ring linearity cannot reproduce the actual fixed-basis and killed-word values. -/
theorem no_coefficient_linear_end :
    ¬ ∃ e : Module.End B (K.X 2), ∀ z, e z = nativeEnd z := by
  rintro ⟨e, he⟩
  have hb : e basisWord = basisWord := (he basisWord).trans nativeEnd_basis
  have hy : e originalWord = originalWord := by
    rw [originalWord_is_coefficient_smul, map_smul, hb]
  have hz : e originalWord = 0 := (he originalWord).trans nativeEnd_originalWord
  exact originalWord_nonzero (hy.symm.trans hz)

/-- The original augmentation has the nonzero original coefficient as its actual readout. -/
theorem original_augmentation_read :
    ((polynomialUnderlyingAugmentation (I := Fin 2) B).f 0).hom originalZeroWord =
      ULift.up innerVariable := originalZeroWord_aug

/-- The same original augmentation readout is killed after the actual whole-chain action. -/
theorem mapped_augmentation_zero :
    ((polynomialUnderlyingAugmentation (I := Fin 2) B).f 0).hom
        (((polynomialUnderlyingEnd (I := Fin 2) B collapse).f 0).hom originalZeroWord) = 0 := by
  have h := polynomialUnderlyingAugmentation_action (I := Fin 2) B collapse originalZeroWord
  rw [originalZeroWord_aug, ULift.down_up, collapse_innerVariable] at h
  exact h

/-- The actual original quotient projection has the coefficient-action square in every degree. -/
theorem whole_quotient_projection_square (p : ℕ) :
    polynomialUnderlyingEnd (I := Fin 2) B collapse ≫ polynomialUnderlyingQuotientProjection B p =
      polynomialUnderlyingQuotientProjection B p ≫ polynomialUnderlyingQuotientEnd B collapse p :=
  polynomialUnderlyingQuotientProjection_naturality B collapse p

/-- The original degree-two word gives a nonzero actual quotient class below its total degree. -/
theorem lower_quotient_class_nonzero : lowerClass ≠ 0 := by
  intro h
  change (polynomialCoefficientFiltration (I := Fin 2) B 2 1).mkQ
    ((polynomialExteriorBasis B 2).repr originalWord) = 0 at h
  have hm : (polynomialExteriorBasis B 2).repr originalWord ∈
      LinearMap.ker (polynomialCoefficientFiltration (I := Fin 2) B 2 1).mkQ := h
  rw [Submodule.ker_mkQ,
    polynomialCoefficientFiltration_eq_bot_of_lt B 2 1 (by omega)] at hm
  have hz : (polynomialExteriorBasis B 2).repr originalWord = 0 := by simpa using hm
  have hw : originalWord = 0 := by
    apply (polynomialExteriorBasis B 2).repr.injective
    rw [hz, map_zero]
  exact originalWord_nonzero hw

/-- The same original coefficient word lies in the actual next filtration. -/
theorem upper_quotient_class_zero : upperClass = 0 := by
  have hp : (MvPolynomial.C innerVariable : P) ∈
      MvPolynomial.restrictTotalDegree (Fin 2) B 0 :=
    (MvPolynomial.isHomogeneous_C _ innerVariable).mem_restrictTotalDegree
  have hm := polynomialCoefficientFiltration_single (I := Fin 2) B 2 2 (by omega)
    topIndex (MvPolynomial.C innerVariable) hp
  change (polynomialCoefficientFiltration (I := Fin 2) B 2 2).mkQ
    ((polynomialExteriorBasis B 2).repr originalWord) = 0
  change (polynomialExteriorBasis B 2).repr originalWord ∈
    LinearMap.ker (polynomialCoefficientFiltration (I := Fin 2) B 2 2).mkQ
  rw [Submodule.ker_mkQ, originalWord_repr]
  exact hm

/-- The actual whole-complex cutoff kills that independently nonzero original quotient class. -/
theorem actual_cutoff_kills_lower_class :
    ((polynomialUnderlyingCutoffMap (R := B) (I := Fin 2) (p := 1) (q := 2)
      (by omega)).f 2).hom lowerClass = 0 := by
  change Submodule.factor
    (polynomialCoefficientFiltration_mono (R := B) (I := Fin 2) 2 (by omega : 1 ≤ 2))
      lowerClass = 0
  rw [lowerClass, Submodule.factor_mk]
  exact upper_quotient_class_zero

/-- The actual cutoff component is not injective, despite its native epimorphism property. -/
theorem actual_cutoff_not_injective :
    ¬ Function.Injective ((polynomialUnderlyingCutoffMap (R := B) (I := Fin 2)
      (p := 1) (q := 2) (by omega)).f 2).hom := by
  intro h
  have hz : lowerClass = 0 := by
    apply h
    rw [actual_cutoff_kills_lower_class, map_zero]
  exact lower_quotient_class_nonzero hz

/-- The same actual cutoff is natural for the whole original coefficient endomorphism. -/
theorem whole_coefficient_cutoff_square :
    polynomialUnderlyingQuotientEnd (I := Fin 2) B collapse 1 ≫
        polynomialUnderlyingCutoffMap (R := B) (I := Fin 2) (by omega : 1 ≤ 2) =
      polynomialUnderlyingCutoffMap (R := B) (I := Fin 2) (by omega : 1 ≤ 2) ≫
        polynomialUnderlyingQuotientEnd B collapse 2 :=
  polynomialUnderlyingQuotientEnd_cutoff collapse (by omega : 1 ≤ 2)

end MathlibExtTest.KoszulComplex.PolynomialCoefficientEnd
