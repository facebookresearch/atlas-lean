import MathlibExt.Algebra.Module.CoefficientConnectingNativeIsomorphismCriterion

/-!
# Original projective coefficient classes in the native connecting reader

Fix the arbitrary ring, independent coefficient module worlds and original readout
and coefficient squares. Assume projectivity only of the original source second
quotient in its original carrier category. Its actual quotient epimorphism earns
an original section through the native projective factor-through construction.

The canonical original projective connecting class then supplies the normalized
native readout, and the sharp original kernel criterion no longer needs a manual
section argument. Source: original projective sections, actual raw connecting
classes, earned chart uniqueness, and the native original-kernel criterion.
-/

noncomputable section

namespace LinearMap

open CategoryTheory CategoryTheory.Limits

universe uR uA uA' uB uB' uC uC' uH

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {A' : Type uA'} [AddCommGroup A'] [Module R A']
  {B : Type uB} [AddCommGroup B] [Module R B]
  {B' : Type uB'} [AddCommGroup B'] [Module R B']
  {C : Type uC} [AddCommGroup C] [Module R C]
  {C' : Type uC'} [AddCommGroup C'] [Module R C']
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (hr : r.comp f₀ = f₁)
  (f₀' : A' →ₗ[R] B') (f₁' : A' →ₗ[R] C') (r' : B' →ₗ[R] C') (hr' : r'.comp f₀' = f₁')
  (τ : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
  (h₀ : f₀'.comp τ = β.comp f₀) (h₁ : f₁'.comp τ = γ.comp f₁)

local notation "π₀" => (coefficientComparisonProjection f₀ f₁ r hr)
local notation "π₁" => (coefficientComparisonProjection f₀' f₁' r' hr')
local notation "q₀" => (coefficientObservationQuotientMap f₀ f₀' τ β h₀)
local notation "q₁" => (coefficientObservationQuotientMap f₁ f₁' τ γ h₁)
local notation "k" => (coefficientComparisonKernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

variable [hP : Projective (ModuleCat.of R (A ⧸ f₁.ker))]

/-- The actual original projective connecting class reads out the chosen native
connecting map in the two earned charts. Native projectivity of the original
source quotient earns the section; no section choice or chart isomorphism is supplied.
Source: the original projective factor-through section and the earned raw/native chart equality. -/
theorem coefficientConnectingNativeδ_original_projective_class :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom ≫
        S.δ ≫ (coefficientConnectingCokernelChartIso
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom =
      toCommonULiftHom.{uR, uA, uA', uH}
        (coefficientComparisonProjectiveConnectingClass
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) := by
  exact coefficientConnectingRawClass_eq_nativeδ_isomorphicCharts
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr)

include hP in
/-- Native projectivity of the original source quotient eliminates a manual section
from the sharp connecting-isomorphism criterion:
\(\delta\text{ invertible}\iff\pi_0(\ker q_0)=0\) and
\(\ker\pi_1\subseteq\operatorname{im}q_0\).
Source: the actual projective section, its earned projection equation, and the
native original-kernel criterion. No global projectivity or flatness is assumed. -/
theorem coefficientConnectingNativeδ_projective_isIso_iff_original_kernel_conditions :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    IsIso S.δ ↔ (∀ a : q₀.ker, π₀ a.val = 0) ∧
      (∀ y : π₁.ker, ∃ a : A ⧸ f₀.ker, q₀ a = y.val) :=
  coefficientConnectingNativeδ_isIso_iff_original_kernel_conditions
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr)

include hP in
/-- Original source-quotient projectivity gives a chart-free monomorphism criterion:
\(\delta\) is monic exactly when \(\pi_0(\ker q_0)=0\).
Source: the actual projective section, native mono normalization and the original
projected-kernel criterion, without a manual section or flatness hypothesis. -/
theorem coefficientConnectingNativeδ_projective_mono_iff_original_kernel_zero :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    Mono S.δ ↔ ∀ a : q₀.ker, π₀ a.val = 0 :=
  (coefficientConnectingNativeδ_mono_iff_original_injective
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr)).trans
      (coefficientConnectingOriginal_injective_iff_projected_first_kernel_zero
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
        (coefficientComparisonProjectiveSection f₀ f₁ r hr)
        (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr))

include hP in
/-- Original source-quotient projectivity gives a chart-free epimorphism criterion:
\(\delta\) is epic exactly when \(\ker\pi_1\subseteq\operatorname{im}q_0\).
Source: the actual projective section, native epi normalization and original target
kernel preimages; global surjectivity of \(q_0\) is unnecessary. -/
theorem coefficientConnectingNativeδ_projective_epi_iff_original_kernel_lifts :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    Epi S.δ ↔ ∀ y : π₁.ker, ∃ a : A ⧸ f₀.ker, q₀ a = y.val :=
  (coefficientConnectingNativeδ_epi_iff_original_surjective
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr)).trans
      (coefficientConnectingOriginal_surjective_iff_target_kernel_lifts
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
        (coefficientComparisonProjectiveSection f₀ f₁ r hr)
        (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr))

end LinearMap
