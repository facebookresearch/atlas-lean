import MathlibExt.Algebra.Module.CoefficientConnectingExactSequenceCharts
import MathlibExt.Algebra.Module.CoefficientConnectingNativeMapCriteria
import MathlibExtTest.Algebra.Module.PolynomialCoefficientNonflatZModEight

/-!
# An original polynomial connecting diagram with zero-divisor coefficients

The source observations are both the identity of \(\mathbb Z[X]\), so their actual
quotient projection has the literal identity section. The target observations are the
identity and the original polynomial cokernel of multiplication by eight. The original
coefficient map is multiplication by two; its two observation maps are that same map and
its composite with the target quotient.

The original two coefficient squares hold by their literal compositions. This supplies
the actual source section required by the raw connecting-class/native snake chart API,
while the target retains the genuine polynomial nonflat coefficient sequence.

Source: the published polynomial coefficient sequence and native original comparison quotients.
-/

noncomputable section

namespace MathlibExtTest.PolynomialConnectingNativeZModEight

open CategoryTheory
open PolynomialCoefficientNonflatZModEight

/-- The original coefficient module is the native integer polynomial module. -/
abbrev coefficients := Polynomial ℤ

/-- The original target residue observation is the actual cokernel quotient by eight. -/
abbrev residueCoefficients := coefficients ⧸ multiplyEight.hom.range

/-- Both original source observations are identity, with their literal original readout. -/
def sourceObservation : coefficients →ₗ[ℤ] coefficients := LinearMap.id

/-- The target first observation is identity. -/
def targetFirstObservation : coefficients →ₗ[ℤ] coefficients := LinearMap.id

/-- The target second observation is the actual polynomial quotient by the range of eight. -/
def targetSecondObservation : coefficients →ₗ[ℤ] residueCoefficients :=
  multiplyEight.hom.range.mkQ

/-- The original coefficient morphism is multiplication by two on the polynomial module. -/
def coefficientTwo : coefficients →ₗ[ℤ] coefficients := (2 : ℤ) • LinearMap.id

/-- The original target-residue coefficient map is the actual quotient
after multiplication by two. -/
def residueCoefficientTwo : coefficients →ₗ[ℤ] residueCoefficients :=
  targetSecondObservation.comp coefficientTwo

/-- The source original readout square is the identity square. -/
theorem sourceReadoutSquare : sourceObservation.comp sourceObservation = sourceObservation := by
  simp [sourceObservation]

/-- The target original readout square uses the actual residue observation. -/
theorem targetReadoutSquare :
    targetSecondObservation.comp targetFirstObservation = targetSecondObservation := by
  simp [targetFirstObservation]

/-- The first original coefficient square is the polynomial multiplication-by-two square. -/
theorem coefficientFirstSquare :
    targetFirstObservation.comp coefficientTwo = coefficientTwo.comp sourceObservation := by
  simp [targetFirstObservation, sourceObservation]

/-- The second original coefficient square is the actual residue map after multiplication by two. -/
theorem coefficientSecondSquare :
    targetSecondObservation.comp coefficientTwo = residueCoefficientTwo.comp sourceObservation := by
  simp [residueCoefficientTwo, sourceObservation]

/-- The original source quotient projection is exactly identity on its actual quotient. -/
theorem sourceProjection_eq_identity :
    LinearMap.coefficientComparisonProjection sourceObservation sourceObservation
      sourceObservation sourceReadoutSquare = LinearMap.id := by
  unfold LinearMap.coefficientComparisonProjection Submodule.factor
  exact Submodule.mapQ_id

/-- The source actual section is identity; its original section equation is earned. -/
def sourceSection : (coefficients ⧸ sourceObservation.ker) →ₗ[ℤ]
    (coefficients ⧸ sourceObservation.ker) := LinearMap.id

/-- The source actual quotient section satisfies the original projection equation. -/
theorem sourceSection_comp :
    (LinearMap.coefficientComparisonProjection sourceObservation sourceObservation
      sourceObservation sourceReadoutSquare).comp sourceSection = LinearMap.id := by
  rw [sourceProjection_eq_identity]
  simp [sourceSection]

/-- The complete native snake input is constructed from the actual polynomial
coefficient squares. -/
def originalPolynomialSnakeInput : ShortComplex.SnakeInput (ModuleCat.{0} ℤ) :=
  LinearMap.coefficientComparisonSnakeInput.{0, 0, 0, 0, 0, 0, 0, 0}
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    coefficientTwo coefficientTwo residueCoefficientTwo
    coefficientFirstSquare coefficientSecondSquare

/-- The original raw polynomial connecting class uses the actual identity source section. -/
def originalPolynomialConnectingClass :=
  LinearMap.coefficientComparisonConnectingClass
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    coefficientTwo coefficientTwo residueCoefficientTwo
    coefficientFirstSquare coefficientSecondSquare
    sourceSection sourceSection_comp

/-- The original scalar-four polynomial coefficient class lies in the actual kernel
of the second observation quotient map. Its image is the original scalar-eight class
in the polynomial residue quotient. -/
theorem polynomialFour_secondKernel :
    sourceObservation.ker.mkQ ((4 : ℤ) • (1 : coefficients)) ∈
      (LinearMap.coefficientObservationQuotientMap sourceObservation targetSecondObservation
        coefficientTwo residueCoefficientTwo coefficientSecondSquare).ker := by
  change targetSecondObservation.ker.mkQ
    (coefficientTwo ((4 : ℤ) • (1 : coefficients))) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change targetSecondObservation (coefficientTwo ((4 : ℤ) • (1 : coefficients))) = 0
  change multiplyEight.hom.range.mkQ ((2 : ℤ) • ((4 : ℤ) • (1 : coefficients))) = 0
  rw [smul_smul]
  change multiplyEight.hom.range.mkQ ((8 : ℤ) • (1 : coefficients)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  refine ⟨1, ?_⟩
  simp [multiplyEight]

/-- The primitive original source kernel class is the literal scalar-four polynomial class. -/
def polynomialFourKernelClass :
    (LinearMap.coefficientObservationQuotientMap sourceObservation targetSecondObservation
      coefficientTwo residueCoefficientTwo coefficientSecondSquare).ker :=
  ⟨sourceObservation.ker.mkQ ((4 : ℤ) • (1 : coefficients)), polynomialFour_secondKernel⟩

/-- The primitive source kernel class is nonzero before applying the native connecting map. -/
theorem polynomialFourKernelClass_ne_zero : polynomialFourKernelClass ≠ 0 := by
  intro hz
  have he := congrArg Subtype.val hz
  have hk := Submodule.Quotient.mk_eq_zero.mp he
  change (4 : ℤ) • (1 : coefficients) = 0 at hk
  have hc := congrArg (Polynomial.lcoeff ℤ 0) hk
  norm_num [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hc

/-- The primitive original scalar-four kernel class has no lift through the first
observation kernel: such a lift would kill the nonzero original scalar-eight class. -/
theorem polynomialFourKernelClass_no_original_lift :
    ¬ ∃ a : (LinearMap.coefficientObservationQuotientMap sourceObservation targetFirstObservation
        coefficientTwo coefficientTwo coefficientFirstSquare).ker,
      (LinearMap.coefficientComparisonProjection sourceObservation sourceObservation
        sourceObservation sourceReadoutSquare) a = polynomialFourKernelClass.val := by
  rintro ⟨a, ha⟩
  rw [sourceProjection_eq_identity] at ha
  change a.val = polynomialFourKernelClass.val at ha
  have hz := a.property
  change LinearMap.coefficientObservationQuotientMap sourceObservation targetFirstObservation
    coefficientTwo coefficientTwo coefficientFirstSquare a.val = 0 at hz
  rw [ha] at hz
  change targetFirstObservation.ker.mkQ
    (coefficientTwo ((4 : ℤ) • (1 : coefficients))) = 0 at hz
  change targetFirstObservation.ker.mkQ ((2 : ℤ) • ((4 : ℤ) • (1 : coefficients))) = 0 at hz
  rw [smul_smul] at hz
  change targetFirstObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients)) = 0 at hz
  exact PolynomialCoefficientNonflatZModEight.originalEightClass_ne_zero hz

/-- The original raw polynomial connecting class is nonzero on the primitive original
kernel class, by the earned coefficient kernel-lift criterion. -/
theorem originalPolynomialConnectingClass_four_ne_zero :
    originalPolynomialConnectingClass polynomialFourKernelClass ≠ 0 := by
  intro hz
  have hl := (LinearMap.coefficientComparisonConnectingClass_lift_iff
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    coefficientTwo coefficientTwo residueCoefficientTwo
    coefficientFirstSquare coefficientSecondSquare
    sourceSection sourceSection_comp polynomialFourKernelClass).1 hz
  exact polynomialFourKernelClass_no_original_lift hl

/-- The actual chosen native polynomial snake connecting map is nonzero. Its zero
reflection criterion was earned from the original chart isomorphisms and raw lifting equations. -/
theorem originalPolynomialSnakeInput_delta_ne_zero : originalPolynomialSnakeInput.δ ≠ 0 := by
  intro hz
  have hr := (LinearMap.coefficientConnectingNativeδ_eq_zero_iff_raw
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    coefficientTwo coefficientTwo residueCoefficientTwo
    coefficientFirstSquare coefficientSecondSquare
    sourceSection sourceSection_comp).1 hz
  exact originalPolynomialConnectingClass_four_ne_zero
    (congrArg (fun f => f polynomialFourKernelClass) hr)

/-- The scalar-eight target polynomial class lies in the actual target lost kernel.
Source: the polynomial quotient by the range of multiplication by eight. -/
theorem polynomialEight_targetKernel :
    (targetFirstObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients))) ∈
      (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
        targetSecondObservation targetReadoutSquare).ker := by
  change targetSecondObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change multiplyEight.hom.range.mkQ ((8 : ℤ) • (1 : coefficients)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  refine ⟨1, ?_⟩
  simp [multiplyEight]

/-- The literal target lift of the primitive source class is the original scalar-eight
polynomial class in the actual target projection kernel. -/
def polynomialEightTargetKernelClass :
    (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
      targetSecondObservation targetReadoutSquare).ker :=
  ⟨targetFirstObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients)), polynomialEight_targetKernel⟩

/-- The original connecting class at four has representative eight in the actual
cokernel of the comparison kernel map. Source: the identity source section, the
multiplication-by-two coefficient map, and the literal raw section-lift formula. -/
theorem originalPolynomialConnectingClass_four_value :
    originalPolynomialConnectingClass polynomialFourKernelClass =
      (LinearMap.coefficientComparisonKernelMap
        sourceObservation sourceObservation sourceObservation sourceReadoutSquare
        targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
        coefficientTwo coefficientTwo residueCoefficientTwo
        coefficientFirstSquare coefficientSecondSquare).range.mkQ
        polynomialEightTargetKernelClass := by
  unfold originalPolynomialConnectingClass
  rw [LinearMap.coefficientComparisonConnectingClass_apply]
  congr 1
  apply Subtype.ext
  change targetFirstObservation.ker.mkQ ((2 : ℤ) • ((4 : ℤ) • (1 : coefficients))) =
    targetFirstObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients))
  rw [smul_smul]
  rfl

/-- The native chosen connecting value at the earned kernel chart of the original
four-class reads out as the literal original eight-class in the target quotient.
Source: the earned native value formula and the original raw representative calculation. -/
theorem originalPolynomialNativeδ_four_value :
    ((LinearMap.coefficientConnectingCokernelChartIso
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      coefficientTwo coefficientTwo residueCoefficientTwo
      coefficientFirstSquare coefficientSecondSquare).hom
      (originalPolynomialSnakeInput.δ
        ((LinearMap.coefficientConnectingKernelChartIso
          sourceObservation sourceObservation sourceObservation sourceReadoutSquare
          targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
          coefficientTwo coefficientTwo residueCoefficientTwo
          coefficientFirstSquare coefficientSecondSquare).hom
          (ULift.{0}.up polynomialFourKernelClass)))).down =
      (LinearMap.coefficientComparisonKernelMap
        sourceObservation sourceObservation sourceObservation sourceReadoutSquare
        targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
        coefficientTwo coefficientTwo residueCoefficientTwo
        coefficientFirstSquare coefficientSecondSquare).range.mkQ
        polynomialEightTargetKernelClass := by
  exact (LinearMap.coefficientConnectingNativeδ_original_value
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    coefficientTwo coefficientTwo residueCoefficientTwo
    coefficientFirstSquare coefficientSecondSquare
    sourceSection sourceSection_comp polynomialFourKernelClass).trans
      originalPolynomialConnectingClass_four_value

/-- The native connecting image of the original primitive four-class is itself
nonzero, before any external tensor readout. Source: the earned individual native
kernel-lift criterion and the actual absence of an original lift. -/
theorem originalPolynomialNativeδ_four_ne_zero :
    originalPolynomialSnakeInput.δ
      ((LinearMap.coefficientConnectingKernelChartIso
        sourceObservation sourceObservation sourceObservation sourceReadoutSquare
        targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
        coefficientTwo coefficientTwo residueCoefficientTwo
        coefficientFirstSquare coefficientSecondSquare).hom
        (ULift.{0}.up polynomialFourKernelClass)) ≠ 0 := by
  intro hz
  exact polynomialFourKernelClass_no_original_lift
    ((LinearMap.coefficientConnectingNativeδ_original_lift_iff
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      coefficientTwo coefficientTwo residueCoefficientTwo
    coefficientFirstSquare coefficientSecondSquare
      sourceSection sourceSection_comp polynomialFourKernelClass).1 hz)

/-- The complete actual original polynomial kernel-class sequence is exact at its
original right kernel term. Source: the earned general original lifting sequence. -/
theorem originalPolynomialConnectingSequence_exact :
    (LinearMap.coefficientConnectingOriginalKernelClassComplex.{0, 0, 0, 0, 0, 0, 0, 0}
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      coefficientTwo coefficientTwo residueCoefficientTwo
      coefficientFirstSquare coefficientSecondSquare sourceSection sourceSection_comp).Exact :=
  LinearMap.coefficientConnectingOriginalKernelClassComplex_exact
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    coefficientTwo coefficientTwo residueCoefficientTwo
    coefficientFirstSquare coefficientSecondSquare
    sourceSection sourceSection_comp

/-- The normalized native connecting map and the original raw polynomial connecting
class are genuinely nonzero, while the actual polynomial eight-map sequence is lost by
the same zero-divisor tensor reader. -/
theorem original_native_connecting_and_nonflat_polynomial_control :
    polynomialFourKernelClass ≠ 0 ∧
      originalPolynomialConnectingClass polynomialFourKernelClass ≠ 0 ∧
      originalPolynomialSnakeInput.δ ≠ 0 ∧
      ¬ (PolynomialCoefficientNonflatZModEight.originalShortComplex.map
        MathlibExtTest.RelativeTensorAcyclicZModEight.tensorEight).ShortExact :=
  ⟨polynomialFourKernelClass_ne_zero, originalPolynomialConnectingClass_four_ne_zero,
    originalPolynomialSnakeInput_delta_ne_zero,
    PolynomialCoefficientNonflatZModEight.tensor_originalShortComplex_not_shortExact⟩

end MathlibExtTest.PolynomialConnectingNativeZModEight
