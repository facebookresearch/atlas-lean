/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.PolynomialFormProjectionInverse
public import MathlibExt.Algebra.Homology.Hochschild.NormalizedDifferentialFormProjection
public import MathlibExt.Algebra.Homology.Hochschild.NormalizedEulerianHodge
public import MathlibExt.Algebra.Homology.Hochschild.AugmentedHochschildCoefficients
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.Determinant
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Module

/-!
# Polynomial form projection with a lifted evaluation coefficient

Use two variables over `ℚ` and the coefficient `ULift.{1} ℚ`, with both variables acting by
evaluation at `1`. The native polynomial differential basis gives a determinant detector.
Signed polynomial antisymmetrization yields an actual degree-two homology class with unscaled
form value `2`; inverse-factorial scaling gives `1`. Coefficient doubling changes those values
to `4` and `2` through the coefficient-naturality square.

The normalized antisymmetric tensor lies in weight two and is killed by weight one. A genuine
unit degeneracy normalizes to zero. Squaring the first variable gives a separate nonidentity
algebra-map square, evaluated in the same coefficient and form coordinates.

The regular-coefficient case uses `AugmentedCoefficients.functor ℚ B B`. For an augmentation
`ε : P → B`, the algebra `P` acts on `B` on the left by `ε(p) * b` and on the right by
`b * ε(p)`.
-/

@[expose] public section
noncomputable section

open CategoryTheory ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Symmetric ModuleCat.Algebra.Hochschild.PolynomialDiagonal
open scoped TensorProduct BigOperators

namespace EulerianFormsCoefficientNaturalityTests

private abbrev A := MvPolynomial (Fin 2) ℚ
private abbrev M := ULift.{1} ℚ
private abbrev Ω := KaehlerDifferential ℚ A
private def augment : A →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun _ => 1)
private instance coefficientAction : Module A M := Module.compHom M augment.toRingHom
private instance coefficientComm : SMulCommClass ℚ A M where
  smul_comm r a m := by
    change ULift.up (r * (augment a * m.down)) = ULift.up (augment a * (r * m.down))
    congr 1
    ring
private instance coefficientTower : IsScalarTower ℚ A M :=
  IsScalarTower.of_algebraMap_smul (fun r m => by
    change augment (algebraMap ℚ A r) • m = r • m
    rw [augment.commutes]
    rfl)

private instance coefficientOppositeAction : Module Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction A M
private instance coefficientActionsComm : SMulCommClass A Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_smulComm A M (R := A)
private instance coefficientOppositeComm : SMulCommClass ℚ Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_smulComm A M (R := ℚ)
private instance coefficientOppositeTower : IsScalarTower ℚ Aᵐᵒᵖ M :=
  Module.oppositeOfCommutingAction_scalarTower A M (R := ℚ)

private abbrev Forms := M ⊗[A] (⋀[A]^2 Ω)
private abbrev C := Symmetric.chainComplex ℚ A M
private abbrev N := Symmetric.normalizedChainComplex ℚ A M
private def m₁ : M := ULift.up 1
private def b := KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)
private def ω : Forms := m₁ ⊗ₜ[A] exteriorPower.ιMulti A 2
  (fun i => KaehlerDifferential.D ℚ A (MvPolynomial.X i))
private def formDetector : Forms →ₗ[ℚ] ℚ :=
  (ULift.moduleEquiv : M ≃ₗ[ℚ] ℚ).toLinearMap.comp
    (((TensorProduct.rid A M).toLinearMap.comp
      (TensorProduct.map (LinearMap.id : M →ₗ[A] M)
        (exteriorPower.alternatingMapLinearEquiv b.det))).restrictScalars ℚ)

private lemma detector_word (m : M) (a : Fin 2 → A) :
    formDetector (m ⊗ₜ[A] exteriorPower.ιMulti A 2
      (fun i => KaehlerDifferential.D ℚ A (a i))) =
        augment (b.det (fun i => KaehlerDifferential.D ℚ A (a i))) * m.down := by
  change ((TensorProduct.rid A M) (TensorProduct.map LinearMap.id
    (exteriorPower.alternatingMapLinearEquiv b.det) _)).down = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, TensorProduct.rid_tmul]
  rfl
private lemma detector_ω : formDetector ω = 1 := by
  rw [ω, detector_word]
  have hb : (fun i : Fin 2 => KaehlerDifferential.D ℚ A (MvPolynomial.X i)) = b := by
    funext i
    exact (KaehlerDifferential.mvPolynomialBasis_apply ℚ (Fin 2) i).symm
  rw [hb, Module.Basis.det_self, map_one]
  simp only [m₁, ULift.down_up, mul_one]

private instance factorialTwo : Invertible ((2 : ℕ).factorial : ℚ) :=
  invertibleOfNonzero (by norm_num)
private def z : C.homology 2 := polynomialAntisymmetrizationHomology ℚ (Fin 2) M 2 ω
private abbrev π := coefficientDifferentialFormHomologyLinearMap ℚ A M 2
private abbrev scaledπ := scaledCoefficientFormHomologyMap ℚ (Fin 2) M 2
private lemma π_z : π z = (2 : ℚ) • ω := by
  have h := coefficientFormHomologyMap_antisymmetrization ℚ (Fin 2) M 2 ω
  change π z = (2 : ℕ) • ω at h
  exact h.trans (Nat.cast_smul_eq_nsmul (R := ℚ) 2 ω).symm
private lemma scaledπ_z : scaledπ z = ω :=
  scaledCoefficientFormHomologyMap_antisymmetrization ℚ (Fin 2) M 2 ω

private def twice : M →ₗ[A] M := (2 : A) • LinearMap.id
private lemma twice_value (m : M) : twice m = (2 : ℚ) • m := by
  change augment (2 : A) • m = (2 : ℚ) • m
  rw [map_ofNat]
private def twiceForms : Forms →ₗ[ℚ] Forms :=
  (TensorProduct.map twice (LinearMap.id : (⋀[A]^2 Ω) →ₗ[A] (⋀[A]^2 Ω))).restrictScalars ℚ
private lemma twiceForms_ω : twiceForms ω = (2 : ℚ) • ω := by
  change TensorProduct.map twice LinearMap.id (m₁ ⊗ₜ[A] exteriorPower.ιMulti A 2 _) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, twice_value]
  rfl
private abbrev twiceH := HomologicalComplex.homologyMap
  (symmetricOriginalCoefficientChainMap ℚ A M twice) 2
private lemma π_twice : π (twiceH.hom z) = (4 : ℚ) • ω := by
  have h := congrArg (fun f : C.homology 2 ⟶ ModuleCat.of ℚ (ULift.{0} Forms) =>
    (f.hom z).down)
    (coefficientDifferentialFormHomologyMap_coefficient ℚ A twice 2)
  change π (twiceH.hom z) = twiceForms (π z) at h
  rw [h, π_z, twiceForms.map_smul, twiceForms_ω, smul_smul]
  norm_num
private lemma scaledπ_twice : scaledπ (twiceH.hom z) = (2 : ℚ) • ω := by
  change (⅟ ((2 : ℕ).factorial : ℚ)) • π (twiceH.hom z) = (2 : ℚ) • ω
  rw [π_twice, smul_smul]
  norm_num [invOf_eq_inv]

private def raw (a : Fin 2 → A) : M ⊗[ℚ] (⨂[ℚ]^2 A) :=
  m₁ ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ a
private def x : Fin 2 → A := MvPolynomial.X
private def y : Fin 2 → A :=
  fun i => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0
private def normalizedWord (a : Fin 2 → A) :
    M ⊗[ℚ] (⨂[ℚ]^2 (quotientCarrier ℚ A)) :=
  (ModuleCat.Algebra.Hochschild.normalizationLevelMap ℚ A M 2).hom (raw a)
private def a₂ : M ⊗[ℚ] (⨂[ℚ]^2 (quotientCarrier ℚ A)) :=
  normalizedWord x - normalizedWord y
private abbrev normalizedπ := normalizedCoefficientDifferentialFormChainMap ℚ A M
private lemma normalized_projection : (normalizedπ.f 2).hom a₂ = ULift.up ((2 : ℚ) • ω) := by
  have h := congrArg (fun f : C.X 2 ⟶ (coefficientDifferentialFormComplex ℚ A M).X 2 =>
    f.hom (raw x - raw y))
    (normalizationLevelMap_differentialForms ℚ A M 2)
  change (normalizedπ.f 2).hom a₂ = ULift.up
    (coefficientFormProjection ℚ A M 2 (raw x - raw y)) at h
  rw [h, map_sub, raw, raw, coefficientFormProjection_tprod,
    coefficientFormProjection_tprod]
  have hy : (fun i : Fin 2 => KaehlerDifferential.D ℚ A (y i)) =
      (fun i => KaehlerDifferential.D ℚ A (x i)) ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> simp [x, y]
  rw [hy, (exteriorPower.ιMulti A 2).map_swap _ (by decide : (0 : Fin 2) ≠ 1),
    TensorProduct.tmul_neg]
  change ULift.up (ω - -ω) = ULift.up ((2 : ℚ) • ω)
  congr 1
  module

private abbrev τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private abbrev swapNormalized := TensorPower.coefficientPermutationRepresentation
  (k := ℚ) (M := M) (V := quotientCarrier ℚ A) 2 τ
private lemma swap_normalized (a : Fin 2 → A) :
    swapNormalized (normalizedWord a) = normalizedWord (a ∘ τ.symm) := by
  have hl : normalizedWord a =
      m₁ ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i => (unitSubmodule ℚ A).mkQ (a i)) :=
    normalizationLevelMap_tmul_tprod ℚ A M 2 m₁ a
  have hr : normalizedWord (a ∘ τ.symm) =
      m₁ ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
        (fun i => (unitSubmodule ℚ A).mkQ (a (τ.symm i))) :=
    normalizationLevelMap_tmul_tprod ℚ A M 2 m₁ (a ∘ τ.symm)
  have hp := TensorPower.coefficientPermutationRepresentation_tprod
    (k := ℚ) (M := M) (V := quotientCarrier ℚ A) 2 τ m₁
    (fun i => (unitSubmodule ℚ A).mkQ (a i))
  exact (congrArg swapNormalized hl).trans (hp.trans hr.symm)
private lemma swap_a₂ : swapNormalized a₂ = -a₂ := by
  have hxy : x ∘ τ.symm = y := by funext i; fin_cases i <;> simp [x, y, τ]
  have hyx : y ∘ τ.symm = x := by funext i; fin_cases i <;> simp [x, y, τ]
  rw [a₂, map_sub, swap_normalized, swap_normalized, hxy, hyx]
  module
private lemma permutations_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
  classical
  have hτ : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
    intro h
    have h01 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    have : (0 : Fin 2) = 1 := by simpa [τ] using h01
    exact (by decide : (0 : Fin 2) ≠ 1) this
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  norm_num [Fintype.card_perm, hτ]
private lemma rational_single (e : Equiv.Perm (Fin 2)) (r : ℚ) :
    TensorPower.coefficientRationalPermutationAction (k := ℚ) (M := M)
        (V := quotientCarrier ℚ A) 2 (MonoidAlgebra.single e r) =
      r • TensorPower.coefficientPermutationRepresentation (k := ℚ) (M := M)
        (V := quotientCarrier ℚ A) 2 e := by
  rw [TensorPower.coefficientRationalPermutationAction, RingHom.comp_apply,
    MonoidAlgebra.mapRingHom_single]
  change TensorPower.coefficientPermutationGroupAlgebraAction (k := ℚ) (M := M)
    (V := quotientCarrier ℚ A) 2 (MonoidAlgebra.single e r) = _
  exact TensorPower.coefficientPermutationGroupAlgebraAction_single 2 e r
private lemma top_operator : normalizedEulerianOperator ℚ A M 2 2 =
    (1 / 2 : ℚ) • (LinearMap.id - swapNormalized) := by
  classical
  have hτ : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
    intro h
    have h01 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    exact (by decide : (0 : Fin 2) ≠ 1) (by simpa [τ] using h01)
  have hs : ((τ.sign : ℤ) : ℚ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  have hg : (∑ e : Equiv.Perm (Fin 2), MonoidAlgebra.single e ((e.sign : ℤ) : ℚ)) =
      MonoidAlgebra.single 1 1 - MonoidAlgebra.single τ 1 := by
    rw [permutations_two, Finset.sum_pair hτ]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, hs,
      MonoidAlgebra.single_neg, sub_eq_add_neg]
  change TensorPower.coefficientRationalPermutationAction (k := ℚ) (M := M)
    (V := quotientCarrier ℚ A) 2 (Equiv.Perm.eulerianElement 2 2) = _
  rw [Equiv.Perm.eulerianElement_top, hg,
    TensorPower.coefficientRationalPermutationAction_smul, map_sub,
    rational_single, rational_single, map_one]
  norm_num <;> rfl
private lemma top_a₂ : normalizedEulerianOperator ℚ A M 2 2 a₂ = a₂ := by
  rw [top_operator, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, swap_a₂]
  module
private lemma lower_a₂ : normalizedEulerianOperator ℚ A M 2 1 a₂ = 0 := by
  have h := congrArg (fun f : Module.End ℚ
      (M ⊗[ℚ] (⨂[ℚ]^2 (quotientCarrier ℚ A))) => f a₂)
    (normalizedEulerianOperator_sum ℚ A M 2)
  have hsum : normalizedEulerianOperator ℚ A M 2 1 a₂ + a₂ = a₂ := by
    simpa [Fin.sum_univ_succ, normalizedEulerianOperator_zero_weight ℚ A M 2 (by decide),
      top_a₂] using h
  exact add_right_cancel (hsum.trans (zero_add a₂).symm)

private def squareX : A →ₐ[ℚ] A := MvPolynomial.aeval
  (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X i)
private lemma square_augmentation : augment.comp squareX = augment := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [augment, squareX]
private lemma square_compatible (a : A) (m : M) :
    (LinearMap.id : M →ₗ[ℚ] M) (a • m) =
      squareX a • (LinearMap.id : M →ₗ[ℚ] M) m := by
  change augment a • m = augment (squareX a) • m
  exact congrArg (fun q : ℚ => q • m) (AlgHom.congr_fun square_augmentation a).symm
private def squareForms := coefficientFormAlgebraLinearMap squareX
  (LinearMap.id : M →ₗ[ℚ] M) square_compatible 2
private abbrev B : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ
private abbrev U : Over B := Over.mk (CommAlgCat.ofHom augment)
private def squareOver : U ⟶ U :=
  Over.homMk (CommAlgCat.ofHom squareX) (CommAlgCat.hom_ext square_augmentation)
private lemma detector_square : formDetector (squareForms ω) = 2 := by
  rw [squareForms, ω, coefficientFormAlgebraLinearMap_differentialWord, detector_word,
    Module.Basis.det_apply, Matrix.det_fin_two]
  change augment (b.repr (KaehlerDifferential.D ℚ A (squareX (MvPolynomial.X 0))) 0 *
      b.repr (KaehlerDifferential.D ℚ A (squareX (MvPolynomial.X 1))) 1 -
    b.repr (KaehlerDifferential.D ℚ A (squareX (MvPolynomial.X 1))) 0 *
      b.repr (KaehlerDifferential.D ℚ A (squareX (MvPolynomial.X 0))) 1) * m₁.down = 2
  simp [b, squareX, augment, m₁, MvPolynomial.pderiv_pow]

/-- Native polynomial signed antisymmetrization produces a nonzero class with raw value two. -/
example : formDetector (π z) = 2 ∧ z ≠ 0 := by
  have hv : formDetector (π z) = 2 := by rw [π_z, map_smul, detector_ω]; norm_num
  refine ⟨hv, ?_⟩
  intro h
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

/-- The inverse-factorial forward map has value one on that same signed class. -/
example : formDetector (scaledπ z) = 1 := by rw [scaledπ_z]; exact detector_ω

/-- The actual coefficient homology map gives four before scaling and two after scaling. -/
example : formDetector (π (twiceH.hom z)) = 4 ∧ formDetector (scaledπ (twiceH.hom z)) = 2 := by
  constructor
  · rw [π_twice, map_smul, detector_ω]
    norm_num
  · rw [scaledπ_twice, map_smul, detector_ω]
    norm_num

/-- Doubling is nonidentity on the actual polynomial Hochschild homology. -/
example : twiceH.hom z ≠ z := by
  intro h
  have hv := congrArg (fun c => formDetector (scaledπ c)) h
  rw [scaledπ_twice, scaledπ_z, map_smul, detector_ω] at hv
  norm_num at hv

/-- The normalized antisymmetric quotient representative is nonzero and has form coordinate two. -/
example : formDetector (((normalizedπ.f 2).hom a₂).down) = 2 ∧ a₂ ≠ 0 := by
  have hv : formDetector (((normalizedπ.f 2).hom a₂).down) = 2 := by
    rw [normalized_projection]
    change formDetector ((2 : ℚ) • ω) = 2
    rw [map_smul, detector_ω]
    norm_num
  refine ⟨hv, ?_⟩
  intro h
  have hN : (a₂ : N.X 2) = (0 : N.X 2) := h
  have hzero := congrArg (fun c : N.X 2 =>
    formDetector (((normalizedπ.f 2).hom c).down)) hN
  have hz : formDetector (((normalizedπ.f 2).hom (0 : N.X 2)).down) = 0 := by
    rw [map_zero]
    change formDetector (0 : Forms) = 0
    exact map_zero _
  have hc : (2 : ℚ) = 0 := hv.symm.trans (hzero.trans hz)
  norm_num at hc

/-- Normalized weight two retains the antisymmetric class and weight one annihilates it. -/
example : normalizedEulerianOperator ℚ A M 2 2 a₂ = a₂ ∧
    normalizedEulerianOperator ℚ A M 2 1 a₂ = 0 := ⟨top_a₂, lower_a₂⟩

/-- A genuine inserted-unit degeneracy is killed by the normalized tensor projection. -/
example : (ModuleCat.Algebra.Hochschild.normalizationLevelMap ℚ A M 2).hom
    ((ModuleCat.Algebra.Hochschild.degeneracy ℚ A M 1 0).hom
      (m₁ ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => MvPolynomial.X 0))) = 0 := by
  rw [ModuleCat.Algebra.Hochschild.degeneracy_tprod]
  exact normalizationLevelMap_unit_factor ℚ A M 2 m₁ _ 0 (by simp [hochschildInsertOne])

/-- The nonidentity algebra-map square sends the first differential factor to a doubled value. -/
example : formDetector (squareForms ω) = 2 ∧
    coefficientDifferentialFormChainMap ℚ A M ≫
        coefficientFormAlgebraComplexMap ℚ squareX LinearMap.id square_compatible =
      originalAlgebraCoefficientChainMap ℚ squareX LinearMap.id square_compatible ≫
        coefficientDifferentialFormChainMap ℚ A M :=
  ⟨detector_square,
    (coefficientDifferentialFormChainMap_algebra ℚ squareX LinearMap.id square_compatible).symm⟩

/-- The same nonidentity polynomial map acts on the actual regular-target augmented complex. -/
example : (((AugmentedCoefficients.functor ℚ B B).map squareOver).f 2).hom
    ((1 : B) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ MvPolynomial.X) =
      (1 : B) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
        (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X i) := by
  have h := AugmentedCoefficients.map_tprod ℚ B B squareOver 2 1 MvPolynomial.X
  have hx : (fun i : Fin 2 => squareOver.left.hom (MvPolynomial.X i)) =
      (fun i => if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X i) := by
    funext i
    change squareX (MvPolynomial.X i) = _
    rw [squareX, MvPolynomial.aeval_X]
  exact h.trans (congrArg (fun a : Fin 2 → A =>
    (1 : B) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ a) hx)

end EulerianFormsCoefficientNaturalityTests

end
