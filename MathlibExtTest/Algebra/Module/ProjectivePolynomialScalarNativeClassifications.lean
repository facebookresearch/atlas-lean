import MathlibExtTest.Algebra.Module.ProjectivePolynomialScalarKernelCriteria

/-!
# Native projective polynomial connecting classifications

The original projective polynomial scalar diagram has literal scalar coefficient
\(s\in\mathbb Z\). Its chosen native connecting map is epic exactly when
\(s\mid8\), and invertible under that same exact condition. Every nonzero scalar
is monic; the native connecting map is zero exactly for scalar zero.

The original eight-polynomial kernel class supplies a genuine nonzero projective
class for every nonzero scalar. These classifications follow from actual original
kernel/preimage conditions and projective native readers, without supplied connecting
isomorphisms, flatness or faithful coefficient-reader assumptions.

Source: original scalar kernel criteria, actual projective native normalization and
the original polynomial eight-class.
-/

noncomputable section

namespace MathlibExtTest.ProjectivePolynomialScalarConnecting

open CategoryTheory
open PolynomialConnectingNativeZModEight

/-- A nonzero scalar has a monic chosen native polynomial connecting map.
Source: original projected-kernel vanishing and the actual projective mono criterion. -/
theorem scalarNativeδ_mono_of_ne_zero (s : ℤ) (hs : s ≠ 0) : Mono (scalarSnakeInput s).δ :=
  (LinearMap.coefficientConnectingNativeδ_projective_mono_iff_original_kernel_zero
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)).2 (scalarFirstKernel_projects_zero s hs)

/-- The chosen native scalar connecting map is epic exactly when \(s\mid8\).
Source: actual original target-kernel lifting and the projective native epi criterion. -/
theorem scalarNativeδ_epi_iff_dvd_eight (s : ℤ) : Epi (scalarSnakeInput s).δ ↔ s ∣ 8 :=
  (LinearMap.coefficientConnectingNativeδ_projective_epi_iff_original_kernel_lifts
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)).trans (scalarTargetKernel_lifts_iff_dvd s)

/-- The chosen native polynomial connecting map is invertible exactly when \(s\mid8\).
Source: the sharp projective original-kernel criterion; divisibility by eight forces
scalar nonzero and constructs the required original target-kernel preimages. -/
theorem scalarNativeδ_isIso_iff_dvd_eight (s : ℤ) : IsIso (scalarSnakeInput s).δ ↔ s ∣ 8 := by
  constructor
  · intro h
    letI := h
    exact (scalarNativeδ_epi_iff_dvd_eight s).1 inferInstance
  · intro h
    have hs : s ≠ 0 := by
      rintro rfl
      norm_num at h
    exact (LinearMap.coefficientConnectingNativeδ_projective_isIso_iff_original_kernel_conditions
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
      (scalarFirstSquare s) (scalarSecondSquare s)).2
        ⟨scalarFirstKernel_projects_zero s hs, scalarTargetKernel_lifts_of_dvd s h⟩

/-- The original eight-polynomial class is in the actual second kernel for every
scalar. Source: its scalar image belongs to the original polynomial eight range. -/
theorem scalarEight_sourceKernel (s : ℤ) :
    sourceObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients)) ∈ (scalarSecondQuotientMap s).ker := by
  change targetSecondObservation.ker.mkQ (s • ((8 : ℤ) • (1 : coefficients))) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change PolynomialCoefficientNonflatZModEight.multiplyEight.hom.range.mkQ
    (s • ((8 : ℤ) • (1 : coefficients))) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  refine ⟨s • (1 : coefficients), ?_⟩
  change (8 : ℤ) • (s • (1 : coefficients)) = s • ((8 : ℤ) • (1 : coefficients))
  rw [smul_smul, smul_smul, mul_comm (8 : ℤ) s]

/-- The primitive original projective scalar kernel class is the actual eight-polynomial
class with its earned second-kernel condition. Source: original scalar coefficient quotients. -/
def scalarEightKernelClass (s : ℤ) : (scalarSecondQuotientMap s).ker :=
  ⟨sourceObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients)), scalarEight_sourceKernel s⟩

/-- The original scalar kernel class is nonzero for every scalar, before any native
or coefficient-reader transport. Source: the actual original polynomial eight-class. -/
theorem scalarEightKernelClass_ne_zero (s : ℤ) : scalarEightKernelClass s ≠ 0 := by
  intro hz
  exact PolynomialCoefficientNonflatZModEight.originalEightClass_ne_zero (congrArg Subtype.val hz)

/-- A nonzero scalar has a nonzero canonical projective connecting class on the
original eight-class. Source: the actual projective lift criterion and vanishing
of all projected first-kernel classes, not an assumed nonzero class. -/
theorem scalarProjectiveClass_eight_ne_zero (s : ℤ) (hs : s ≠ 0) :
    scalarProjectiveClass s (scalarEightKernelClass s) ≠ 0 := by
  intro hz
  obtain ⟨a, ha⟩ := (LinearMap.coefficientComparisonProjectiveConnectingClass_lift_iff
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s) (scalarEightKernelClass s)).1 hz
  exact scalarEightKernelClass_ne_zero s
    (Subtype.ext (ha.symm.trans (scalarFirstKernel_projects_zero s hs a)))

/-- The actual scalar-zero original projective connecting map is zero.
Source: original identity-section normalization and the literal coefficient-zero kernel lift. -/
theorem scalarProjectiveClass_zero : scalarProjectiveClass 0 = 0 := by
  have hq : scalarFirstQuotientMap 0 = 0 := by
    apply sourceObservation.ker.quot_hom_ext
    intro p
    change targetFirstObservation.ker.mkQ ((0 : ℤ) • p) = 0
    simp
  rw [scalarProjectiveClass_identitySection]
  apply LinearMap.ext
  intro x
  have hx : LinearMap.coefficientComparisonSectionKernelLift
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      (scalarCoefficient 0) (scalarCoefficient 0) (scalarResidueCoefficient 0)
      (scalarFirstSquare 0) (scalarSecondSquare 0) sourceSection sourceSection_comp x = 0 := by
    apply Subtype.ext
    change scalarFirstQuotientMap 0 (sourceSection x.val) = 0
    rw [hq, LinearMap.zero_apply]
  rw [LinearMap.coefficientComparisonConnectingClass_apply, hx, map_zero]

/-- The chosen scalar-zero native connecting map is zero, earned through the
canonical projective reader. Source: projective class zero and native reader zero reflection. -/
theorem scalarNativeδ_zero : (scalarSnakeInput 0).δ = 0 := by
  have hr : scalarNativeClassReader 0 = 0 := by
    change (scalarProjectiveClass 0).comp
      (LinearMap.coefficientNativeKernelClassEquiv
        sourceObservation sourceObservation sourceObservation sourceReadoutSquare
        targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
        (scalarCoefficient 0) (scalarCoefficient 0) (scalarResidueCoefficient 0)
        (scalarFirstSquare 0) (scalarSecondSquare 0)).toLinearMap = 0
    rw [scalarProjectiveClass_zero]
    simp
  exact (LinearMap.coefficientNativeProjectiveConnectingReader_eq_zero_iff_nativeδ
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient 0) (scalarCoefficient 0) (scalarResidueCoefficient 0)
    (scalarFirstSquare 0) (scalarSecondSquare 0)).1 hr

/-- A nonzero scalar has a genuinely nonzero chosen native connecting map.
Source: canonical reader zero reflection and the original nonzero projective eight-class. -/
theorem scalarNativeδ_ne_zero (s : ℤ) (hs : s ≠ 0) : (scalarSnakeInput s).δ ≠ 0 := by
  intro hz
  have hr : scalarNativeClassReader s = 0 :=
    (LinearMap.coefficientNativeProjectiveConnectingReader_eq_zero_iff_nativeδ
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
      (scalarFirstSquare s) (scalarSecondSquare s)).2 hz
  let eK := LinearMap.coefficientNativeKernelClassEquiv.{0, 0, 0, 0, 0, 0, 0, 0}
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)
  have hv := congrArg (fun f => f (eK.symm (scalarEightKernelClass s))) hr
  change scalarProjectiveClass s (eK (eK.symm (scalarEightKernelClass s))) = 0 at hv
  rw [eK.apply_symm_apply] at hv
  exact scalarProjectiveClass_eight_ne_zero s hs hv

/-- The native scalar connecting map vanishes exactly for scalar zero.
Source: the separately earned zero map and genuine nonzero projective eight-class controls. -/
theorem scalarNativeδ_eq_zero_iff (s : ℤ) : (scalarSnakeInput s).δ = 0 ↔ s = 0 := by
  constructor
  · intro hz
    by_contra hs
    exact scalarNativeδ_ne_zero s hs hz
  · rintro rfl
    exact scalarNativeδ_zero

/-- Scalars two and negative one give earned native isomorphisms, while scalar
three gives a monic non-epic map and scalar zero vanishes. The same actual tensor
reader still destroys the original polynomial eight-map sequence.
Source: exact scalar classifications and the published polynomial nonflat control. -/
theorem scalar_native_positive_negative_and_nonflat_controls :
    IsIso (scalarSnakeInput 2).δ ∧ IsIso (scalarSnakeInput (-1)).δ ∧
      Mono (scalarSnakeInput 3).δ ∧ ¬ Epi (scalarSnakeInput 3).δ ∧
      (scalarSnakeInput 0).δ = 0 ∧
      ¬ (PolynomialCoefficientNonflatZModEight.originalShortComplex.map
        RelativeTensorAcyclicZModEight.tensorEight).ShortExact := by
  refine ⟨(scalarNativeδ_isIso_iff_dvd_eight 2).2 (by norm_num),
    (scalarNativeδ_isIso_iff_dvd_eight (-1)).2 (by norm_num),
    scalarNativeδ_mono_of_ne_zero 3 (by norm_num), ?_, scalarNativeδ_zero,
    PolynomialCoefficientNonflatZModEight.tensor_originalShortComplex_not_shortExact⟩
  intro h
  have hd := (scalarNativeδ_epi_iff_dvd_eight 3).1 h
  norm_num at hd

end MathlibExtTest.ProjectivePolynomialScalarConnecting
