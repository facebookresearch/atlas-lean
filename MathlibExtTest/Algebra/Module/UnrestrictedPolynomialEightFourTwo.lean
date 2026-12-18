import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedComplexIso
import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedZeroReflection
import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedMono
import MathlibExt.Algebra.Homology.ShortComplex.NativeConnectingMiddleMonoEpi
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum

/-!
# Original polynomial eight-four-two connecting data without a source section

Let \(A=\mathbb Z[X]\). The source observations are quotient by eight and by four;
the target observations are quotient by four and by two. Original coefficient maps
are the corresponding reductions, with identity on \(A\). Their original squares
construct the native snake input and unrestricted connecting class.

The source quotient projection is the original reduction from eight to four. It
has no supplied projective or section structure. The unrestricted native exactness
API supplies original connecting classes directly from these actual quotient maps.

Source: native submodule factor maps and the actual unrestricted original connecting construction.
-/

noncomputable section

namespace MathlibExtTest.UnrestrictedPolynomialEightFourTwo

open CategoryTheory CategoryTheory.Limits

abbrev coefficients := Polynomial ℤ

/-- Original scalar multiplication on the integer polynomial module. -/
def multiply (n : ℤ) : coefficients →ₗ[ℤ] coefficients := n • LinearMap.id

/-- Original eight-polynomials belong to the original four-polynomial range. -/
theorem rangeEight_le_four : (multiply 8).range ≤ (multiply 4).range := by
  rintro x ⟨p, rfl⟩
  refine ⟨(2 : ℤ) • p, ?_⟩
  change (4 : ℤ) • ((2 : ℤ) • p) = (8 : ℤ) • p
  rw [smul_smul]
  rfl

/-- Original four-polynomials belong to the original two-polynomial range. -/
theorem rangeFour_le_two : (multiply 4).range ≤ (multiply 2).range := by
  rintro x ⟨p, rfl⟩
  refine ⟨(2 : ℤ) • p, ?_⟩
  change (2 : ℤ) • ((2 : ℤ) • p) = (4 : ℤ) • p
  rw [smul_smul]
  rfl

/-- The original observations retain their actual polynomial quotient kernels. -/
abbrev observeEight := (multiply 8).range.mkQ
abbrev observeFour := (multiply 4).range.mkQ
abbrev observeTwo := (multiply 2).range.mkQ

/-- The original reduction from polynomial quotient eight to quotient four. -/
abbrev reduceEightFour := Submodule.factor rangeEight_le_four

/-- The original reduction from quotient four to quotient two. -/
abbrev reduceFourTwo := Submodule.factor rangeFour_le_two

/-- The source actual readout square is the original eight-four reduction square. -/
theorem sourceSquare : reduceEightFour.comp observeEight = observeFour :=
  Submodule.factor_comp_mk rangeEight_le_four

/-- The target actual readout square is the original four-two reduction square. -/
theorem targetSquare : reduceFourTwo.comp observeFour = observeTwo :=
  Submodule.factor_comp_mk rangeFour_le_two

/-- The first actual coefficient square uses original eight-four reduction. -/
theorem firstCoefficientSquare :
    observeFour.comp LinearMap.id = reduceEightFour.comp observeEight := by
  rw [sourceSquare]
  simp

/-- The second actual coefficient square uses original four-two reduction. -/
theorem secondCoefficientSquare :
    observeTwo.comp LinearMap.id = reduceFourTwo.comp observeFour := by
  rw [targetSquare]
  simp

/-- The actual original source projection is the polynomial eight-four reduction
between the two observation-kernel quotients. -/
abbrev sourceProjection := LinearMap.coefficientComparisonProjection
  observeEight observeFour reduceEightFour sourceSquare

/-- The original first coefficient quotient map is the same actual source projection. -/
abbrev firstCoefficientQuotient := LinearMap.coefficientObservationQuotientMap
  observeEight observeFour LinearMap.id reduceEightFour firstCoefficientSquare

/-- The original second coefficient quotient map is original four-two reduction. -/
abbrev secondCoefficientQuotient := LinearMap.coefficientObservationQuotientMap
  observeFour observeTwo LinearMap.id reduceFourTwo secondCoefficientSquare

/-- The two original maps on the first quotient are equal by actual original
representatives, not a supplied kernel comparison. -/
theorem firstCoefficientQuotient_eq_sourceProjection :
    firstCoefficientQuotient = sourceProjection := by
  apply observeEight.ker.quot_hom_ext
  intro p
  rfl

/-- The actual native eight-four-two input retains all original reduction maps. -/
def originalSnakeInput : ShortComplex.SnakeInput (ModuleCat.{0} ℤ) :=
  LinearMap.coefficientComparisonSnakeInput.{0, 0, 0, 0, 0, 0, 0, 0}
    observeEight observeFour reduceEightFour sourceSquare
    observeFour observeTwo reduceFourTwo targetSquare
    LinearMap.id reduceEightFour reduceFourTwo firstCoefficientSquare secondCoefficientSquare

/-- The unrestricted original connecting class uses the actual native input,
without a source projectivity or section hypothesis. -/
def originalConnectingClass :=
  LinearMap.coefficientOriginalNativeConnectingClass.{0, 0, 0, 0, 0, 0, 0, 0}
    observeEight observeFour reduceEightFour sourceSquare
    observeFour observeTwo reduceFourTwo targetSquare
    LinearMap.id reduceEightFour reduceFourTwo firstCoefficientSquare secondCoefficientSquare

/-- The original scalar-two polynomial class lies in the actual second coefficient kernel. -/
theorem originalTwo_secondKernel : observeFour.ker.mkQ ((2 : ℤ) • (1 : coefficients)) ∈
    secondCoefficientQuotient.ker := by
  change observeTwo.ker.mkQ ((2 : ℤ) • (1 : coefficients)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change (multiply 2).range.mkQ ((2 : ℤ) • (1 : coefficients)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact ⟨1, rfl⟩

/-- The original primitive second-kernel class is the literal polynomial scalar-two class. -/
def originalTwoKernelClass : secondCoefficientQuotient.ker :=
  ⟨observeFour.ker.mkQ ((2 : ℤ) • (1 : coefficients)), originalTwo_secondKernel⟩

/-- The original scalar-two class is genuinely nonzero modulo original four-polynomials. -/
theorem originalTwoKernelClass_ne_zero : originalTwoKernelClass ≠ 0 := by
  intro hz
  have he := congrArg Subtype.val hz
  have hk := Submodule.Quotient.mk_eq_zero.mp he
  change (multiply 4).range.mkQ ((2 : ℤ) • (1 : coefficients)) = 0 at hk
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_eq_zero.mp hk
  change (4 : ℤ) • p = (2 : ℤ) • (1 : coefficients) at hp
  have hc := congrArg (Polynomial.lcoeff ℤ 0) hp
  norm_num [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hc
  have hd : (4 : ℤ) ∣ 2 := ⟨Polynomial.coeff p 0, hc.symm⟩
  norm_num at hd

/-- The primitive original class has no original first-kernel lift: the first
coefficient quotient is the actual source projection and kills every such kernel class. -/
theorem originalTwoKernelClass_no_first_kernel_lift :
    ¬ ∃ a : firstCoefficientQuotient.ker, sourceProjection a.val = originalTwoKernelClass.val := by
  rintro ⟨a, ha⟩
  have hz := a.property
  rw [firstCoefficientQuotient_eq_sourceProjection] at hz
  exact originalTwoKernelClass_ne_zero (Subtype.ext (ha.symm.trans hz))

/-- The unrestricted original connecting class is nonzero on the primitive
polynomial two-class, by actual native exactness, without a supplied global section. -/
theorem originalConnectingClass_two_ne_zero :
    originalConnectingClass originalTwoKernelClass ≠ 0 := by
  intro hz
  exact originalTwoKernelClass_no_first_kernel_lift
    ((LinearMap.coefficientOriginalNativeConnectingClass_lift_iff
      observeEight observeFour reduceEightFour sourceSquare
      observeFour observeTwo reduceFourTwo targetSquare
      LinearMap.id reduceEightFour reduceFourTwo firstCoefficientSquare secondCoefficientSquare
      originalTwoKernelClass).1 hz)

/-- The actual chosen native eight-four-two connecting map is genuinely nonzero,
by unrestricted original class zero reflection and the actual primitive two-class.
No source projection section or projectivity is assumed. -/
theorem originalSnakeInput_delta_ne_zero : originalSnakeInput.δ ≠ 0 := by
  intro hz
  have hd := (LinearMap.coefficientOriginalNativeConnectingClass_zero_iff_nativeδ
    observeEight observeFour reduceEightFour sourceSquare
    observeFour observeTwo reduceFourTwo targetSquare
    LinearMap.id reduceEightFour reduceFourTwo firstCoefficientSquare secondCoefficientSquare).2 hz
  exact originalConnectingClass_two_ne_zero (congrArg (fun f => f originalTwoKernelClass) hd)

/-- The actual original first coefficient quotient is surjective because it is
exactly the original source quotient factor projection. -/
theorem firstCoefficientQuotient_surjective : Function.Surjective firstCoefficientQuotient := by
  rw [firstCoefficientQuotient_eq_sourceProjection]
  exact LinearMap.coefficientComparisonProjection_surjective
    observeEight observeFour reduceEightFour sourceSquare

/-- The actual middle vertical quotient component is epic in the native model,
by original first-coefficient surjectivity and canonical common-ULift reflection. -/
theorem originalSnakeInput_middle_epi : Epi originalSnakeInput.v₁₂.τ₂ := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro y
  obtain ⟨x, hx⟩ := firstCoefficientQuotient_surjective y.down
  refine ⟨ULift.up x, ?_⟩
  apply ULift.ext
  exact hx

/-- The actual chosen native connecting map is epic without a source section.
Source: the original first-coefficient quotient surjectivity and native connecting exactness. -/
theorem originalSnakeInput_delta_epi : Epi originalSnakeInput.δ := by
  letI := originalSnakeInput_middle_epi
  exact ShortComplex.SnakeInput.epi_δ_of_middle_epi originalSnakeInput

/-- The actual chosen native eight-four-two connecting map is monic without a
source section: the first coefficient quotient is the actual source projection,
so all its kernel classes have zero original projection. -/
theorem originalSnakeInput_delta_mono : Mono originalSnakeInput.δ := by
  apply (LinearMap.coefficientOriginalNativeδ_mono_iff_original_kernel_zero
    observeEight observeFour reduceEightFour sourceSquare
    observeFour observeTwo reduceFourTwo targetSquare
    LinearMap.id reduceEightFour reduceFourTwo firstCoefficientSquare secondCoefficientSquare).2
  intro a
  have h := a.property
  rw [firstCoefficientQuotient_eq_sourceProjection] at h
  exact h

/-- The actual chosen native eight-four-two connecting map is an earned isomorphism,
although the original source quotient projection is nonsplit. Source: its independently
earned monicity and epimorphism and native balancedness, not a desired isomorphism premise. -/
theorem originalSnakeInput_delta_isIso : IsIso originalSnakeInput.δ := by
  letI := originalSnakeInput_delta_mono
  letI := originalSnakeInput_delta_epi
  exact isIso_of_mono_of_epi originalSnakeInput.δ

end MathlibExtTest.UnrestrictedPolynomialEightFourTwo
