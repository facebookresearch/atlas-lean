/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerAffine
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerTransportCube
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerPushoutCoherence
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerSymmetry
public import MathlibExtTest.Algebra.Category.CommAlgCat.FramedMapDerivationTorsors

/-!
# Integral nonflat clients for actual Baer transport

The two original relative maps use the nonflat polynomial coefficient module
restricted along `X ↦ 0`. The Baer map of their two nonidentity translations
moves the actual common fiber lift by kernel coefficient two.

The literal swap retains that lift, two negative target shifts recover the
actual reference Baer map, coefficient doubling gives vector coefficient
four, and base pullback by `X ↦ 0` kills the actual translated-map difference.
All statements concern the actual quotient or compatible-pair algebra maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CommAlgCat CommAlgCat.FramedSquareZeroExtension
open scoped ModuleCat.Algebra

namespace MathlibExtTest.FramedBaerTorsorTransport

abbrev S := MathlibExtTest.FramedMapDerivationTorsors.S
abbrev M := MathlibExtTest.FramedMapDerivationTorsors.M
abbrev N := MathlibExtTest.FramedMapDerivationTorsors.N
abbrev e := MathlibExtTest.FramedMapDerivationTorsors.sourceExtension
abbrev f := MathlibExtTest.FramedMapDerivationTorsors.targetExtension
abbrev sourceSum := e.baerSumRep e
abbrev targetSum := f.baerSumRep f

/-- The actual Baer map of the two noninvertible coefficient references. -/
def referenceBaer : RelativeHom MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient sourceSum targetSum :=
  MathlibExtTest.FramedMapDerivationTorsors.reference.baerSumRep MathlibExtTest.FramedMapDerivationTorsors.reference

/-- The actual Baer map of both nonidentity relative translations. -/
def shiftedBaer : RelativeHom MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient sourceSum targetSum :=
  MathlibExtTest.FramedMapDerivationTorsors.translated.baerSumRep MathlibExtTest.FramedMapDerivationTorsors.translated

/-- The actual common source fiber lift of the indeterminate. -/
def variableFiber : e.baerFiber e :=
  ⟨(((Polynomial.X, 0) : ↥e.E), ((Polynomial.X, 0) : ↥e.E)), rfl⟩

/-- Its actual antidiagonal quotient image. -/
def variable : ↥sourceSum.E := baerQuotientMk e e variableFiber

/-- The actual target quotient value of the unshifted reference map. -/
def referenceVariable : ↥targetSum.E := referenceBaer.hom.hom variable

/-- The source quotient lift retains the polynomial indeterminate as its residue. -/
@[simp]
theorem variable_proj : sourceSum.proj.hom variable = Polynomial.X := by
  exact baerQuotientMk_proj e e variableFiber

/-- The two actual translations add their native target-valued derivation vectors. -/
theorem shiftedBaer_action : shiftedBaer =
    (MathlibExtTest.FramedMapDerivationTorsors.derivative + MathlibExtTest.FramedMapDerivationTorsors.derivative) +ᵥ referenceBaer :=
  RelativeHom.baerSumRep_derivation_vadd MathlibExtTest.FramedMapDerivationTorsors.derivative MathlibExtTest.FramedMapDerivationTorsors.derivative
    MathlibExtTest.FramedMapDerivationTorsors.reference MathlibExtTest.FramedMapDerivationTorsors.reference

/-- The actual Baer-map vector difference is the sum of both original differences. -/
theorem shiftedBaer_coordinate :
    (shiftedBaer -ᵥ referenceBaer : Derivation ℤ ↥S N.carrier) =
      MathlibExtTest.FramedMapDerivationTorsors.derivative + MathlibExtTest.FramedMapDerivationTorsors.derivative := by
  rw [shiftedBaer_action, RelativeHom.derivation_vadd_vsub]

/-- The original target-valued derivation sum has actual coefficient two on the indeterminate. -/
@[simp]
theorem derivative_sum_X : (MathlibExtTest.FramedMapDerivationTorsors.derivative + MathlibExtTest.FramedMapDerivationTorsors.derivative) Polynomial.X =
    (2 : N.carrier) := by
  change MathlibExtTest.FramedMapDerivationTorsors.derivative Polynomial.X + MathlibExtTest.FramedMapDerivationTorsors.derivative Polynomial.X = (2 : N.carrier)
  simp only [MathlibExtTest.FramedMapDerivationTorsors.derivative_X, one_add_one_eq_two]

/-- The actual quotient map moves the original fiber lift by kernel coefficient two. -/
theorem shiftedBaer_variable : shiftedBaer.hom.hom variable =
    referenceVariable + targetSum.framingInclusion (2 : N.carrier) := by
  rw [shiftedBaer_action, RelativeHom.derivation_vadd_apply, variable_proj, derivative_sum_X]

/-- Its native vector difference retains the same nonzero actual coefficient two. -/
theorem shiftedBaer_difference_X :
    (shiftedBaer -ᵥ referenceBaer : Derivation ℤ ↥S N.carrier) Polynomial.X = 2 := by
  rw [shiftedBaer_coordinate, derivative_sum_X]

/-- The actual translated Baer map is distinct from the actual reference map. -/
theorem shiftedBaer_ne_reference : shiftedBaer ≠ referenceBaer := by
  intro h
  have hv := congrArg (fun r : RelativeHom MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient sourceSum targetSum =>
    r.hom.hom variable) h
  rw [shiftedBaer_variable] at hv
  have hk : targetSum.framingInclusion (2 : N.carrier) = 0 :=
    add_left_cancel (hv.trans (add_zero referenceVariable).symm)
  have htwo : (2 : N.carrier) = 0 := targetSum.framingInclusion_injective
    (hk.trans (map_zero targetSum.framingInclusion).symm)
  have hz : (2 : ℤ) = 0 := by
    simpa only [Polynomial.coeff_ofNat_zero, Polynomial.coeff_zero] using
      congrArg (fun p : Polynomial ℤ => p.coeff 0) htwo
  exact (by decide : (2 : ℤ) ≠ 0) hz

/-- The actual target coefficient module in this Baer client is nonflat. -/
theorem coefficient_not_flat : ¬ Module.Flat ↥S N.carrier := MathlibExtTest.FramedMapDerivationTorsors.coefficient_not_flat

/-- The actual target Baer shift induced by the two original framed target shifts. -/
def targetBaerShift : targetSum ⟶ targetSum :=
  Hom.baerSumMap MathlibExtTest.FramedMapDerivationTorsors.targetShift MathlibExtTest.FramedMapDerivationTorsors.targetShift

/-- The actual negative target Baer shift induced by the two negative target maps. -/
def targetBaerNegative : targetSum ⟶ targetSum :=
  Hom.baerSumMap MathlibExtTest.FramedMapDerivationTorsors.targetNegativeShift MathlibExtTest.FramedMapDerivationTorsors.targetNegativeShift

/-- The actual target Baer shift has the sum of both native derivations. -/
theorem targetBaerShift_derivation : targetBaerShift =
    Hom.ofDerivation targetSum (MathlibExtTest.FramedMapDerivationTorsors.derivative + MathlibExtTest.FramedMapDerivationTorsors.derivative) :=
  Hom.baerSumMap_ofDerivation f f MathlibExtTest.FramedMapDerivationTorsors.derivative MathlibExtTest.FramedMapDerivationTorsors.derivative

/-- The actual negative target maps recover the two original references before forming the sum. -/
theorem shiftedBaer_negative :
    shiftedBaer.comp (RelativeHom.ofHom targetBaerNegative) = referenceBaer := by
  have h := RelativeHom.baerSumRep_comp MathlibExtTest.FramedMapDerivationTorsors.translated MathlibExtTest.FramedMapDerivationTorsors.translated
    (RelativeHom.ofHom MathlibExtTest.FramedMapDerivationTorsors.targetNegativeShift) (RelativeHom.ofHom MathlibExtTest.FramedMapDerivationTorsors.targetNegativeShift)
  simpa only [MathlibExtTest.FramedMapDerivationTorsors.translated_negative] using h.symm

/-- The two actual target Baer maps are inverse framed endomorphisms. -/
theorem targetBaerShift_negative : targetBaerShift ≫ targetBaerNegative = 𝟙 targetSum := by
  have h := Hom.baerSumMap_comp MathlibExtTest.FramedMapDerivationTorsors.targetShift MathlibExtTest.FramedMapDerivationTorsors.targetShift
    MathlibExtTest.FramedMapDerivationTorsors.targetNegativeShift MathlibExtTest.FramedMapDerivationTorsors.targetNegativeShift
  simpa only [MathlibExtTest.FramedMapDerivationTorsors.targetShift_negative,
    Hom.baerSumMap_id] using h.symm

/-- The actual swap of the equal input fibers fixes the literal original quotient lift. -/
theorem swap_variable : (baerSwapHom e e).hom.hom variable = variable := by
  change (baerSwapHom e e).hom.hom (baerQuotientMk e e variableFiber) =
    baerQuotientMk e e variableFiber
  have hx : baerSwapFiber e e variableFiber = variableFiber := Subtype.ext rfl
  simpa only [baerSwapHom_mk] using congrArg (baerQuotientMk e e) hx

/-- An actual noninvertible coefficient endomap on the nonflat target module. -/
def doubleCoefficient : N.carrier →ₗ[↥S] N.carrier := (2 : ↥S) • LinearMap.id

/-- Coefficient doubling has its literal integral polynomial value. -/
@[simp]
theorem doubleCoefficient_apply (n : N.carrier) : doubleCoefficient n = (2 : Polynomial ℤ) * n := by
  change MathlibExtTest.FramedMapDerivationTorsors.zeroBase.hom (2 : Polynomial ℤ) * n = 2 * n
  rw [map_ofNat]

/-- Doubling has an actual commutative coefficient square with the zero reference coefficient map. -/
theorem doubleCoefficient_square : doubleCoefficient.comp MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient =
    MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient.comp (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) := by
  ext m
  simp [MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient]

/-- The actual coefficient-square pushout of the shifted Baer map. -/
def coefficientShiftedBaer : RelativeHom MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient
    (sourceSum.pushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier))
    (targetSum.pushout doubleCoefficient) :=
  shiftedBaer.pushoutAlong LinearMap.id doubleCoefficient MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient
    doubleCoefficient_square

/-- The actual coefficient-square pushout of the reference Baer map. -/
def coefficientReferenceBaer : RelativeHom MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient
    (sourceSum.pushout (LinearMap.id : M.carrier →ₗ[↥S] M.carrier))
    (targetSum.pushout doubleCoefficient) :=
  referenceBaer.pushoutAlong LinearMap.id doubleCoefficient MathlibExtTest.FramedMapDerivationTorsors.zeroCoefficient
    doubleCoefficient_square

/-- The actual transported relative difference doubles its native coefficient vector. -/
theorem coefficientShifted_coordinate :
    (coefficientShiftedBaer -ᵥ coefficientReferenceBaer : Derivation ℤ ↥S N.carrier) =
      doubleCoefficient.compDer (MathlibExtTest.FramedMapDerivationTorsors.derivative + MathlibExtTest.FramedMapDerivationTorsors.derivative) := by
  rw [coefficientShiftedBaer, coefficientReferenceBaer,
    RelativeHom.derivation_vsub_pushoutAlong, shiftedBaer_coordinate]

/-- The transported vector difference has actual integral coefficient four on the indeterminate. -/
theorem coefficientShifted_difference_X :
    (coefficientShiftedBaer -ᵥ coefficientReferenceBaer : Derivation ℤ ↥S N.carrier) Polynomial.X = 4 := by
  rw [coefficientShifted_coordinate]
  change doubleCoefficient ((MathlibExtTest.FramedMapDerivationTorsors.derivative + MathlibExtTest.FramedMapDerivationTorsors.derivative) Polynomial.X) = 4
  rw [derivative_sum_X, doubleCoefficient_apply]
  exact (Nat.cast_mul (α := Polynomial ℤ) 2 2).symm

/-- The native derivation transport vanishes along the actual polynomial evaluation map. -/
theorem zeroBase_derivation : basePullbackDerivation MathlibExtTest.FramedMapDerivationTorsors.zeroBase MathlibExtTest.FramedMapDerivationTorsors.derivative = 0 := by
  apply Derivation.ext
  intro p
  rw [basePullbackDerivation_apply]
  change MathlibExtTest.FramedMapDerivationTorsors.derivative (Polynomial.aeval (0 : Polynomial ℤ) p) = 0
  rw [MathlibExtTest.FramedMapDerivationTorsors.derivative.map_aeval, map_zero, smul_zero]

/-- The actual pulled-back Baer translation becomes its actual reference map. -/
theorem zeroBase_shiftedBaer : basePullbackMapRelative MathlibExtTest.FramedMapDerivationTorsors.zeroBase shiftedBaer =
    basePullbackMapRelative MathlibExtTest.FramedMapDerivationTorsors.zeroBase referenceBaer := by
  simp only [shiftedBaer_action, RelativeHom.derivation_vadd_basePullback,
    (basePullbackDerivation MathlibExtTest.FramedMapDerivationTorsors.zeroBase).map_add,
    zeroBase_derivation, add_zero, zero_vadd]

end MathlibExtTest.FramedBaerTorsorTransport
